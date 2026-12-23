/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.TypedCherryStrongLaw.AlmostSure
public import Mathlib.Data.Tree.Basic
public import Mathlib.Data.Finset.Sym
public import Mathlib.Logic.Relation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.Data.List.GetD
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-!
# Typed cherries and pendants in two-type ERM trees

For independent uniform split noise and normalized nonnegative rows with neither type certain
to reproduce only itself, the leaf mean has an exact formula away from differences `±2`.
Under cherry communication the ten count densities and within-parent proportions converge almost
surely; for distinct offspring means their centered fluctuations have Gaussian limits below and
at the critical difference `3 / 2`.

## References

* [L. Popovic and M. Rivas, *Topology and inference for Yule trees with multiple states*
  (arXiv:1409.2957, §2, Lemma 2.1, Theorems 2.6 and 2.9, Corollary 2.11)][popovicRivas2016]
  (not read; unverified).
-/

@[expose] public section

namespace WantedExt.Biology.TypedCherryStrongLawWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- **Leaf types of a typed binary tree.** The list of the types of the leaves of a binary tree
whose nodes carry types, read from left to right. A leaf is a node with no children, and its type
is the type stored at it.

Source: L. Popovic and M. Rivas, *Topology and inference for Yule trees with multiple states*,
Journal of Mathematical Biology 73 (2016), 1251–1291, https://doi.org/10.1007/s00285-016-0992-6;
numbering of arXiv:1409.2957 (2014), *Topology and inference for multi-type Yule trees* (the version
read), Section 2, p. 4. -/
def leafTypes : BinaryTree (Fin 2) → List (Fin 2)
  | .nil => []
  | .node j .nil .nil => [j]
  | .node _ l r => leafTypes l ++ leafTypes r

/-- **Branching at a leaf.** The tree obtained from a typed binary tree by turning its leaf at
position `k`, counting the leaves from left to right from `0`, into a branch point of the same
type carrying two new leaves, of type `a` on the left and of type `b` on the right. A tree with at
most `k` leaves is unchanged.

Source: L. Popovic and M. Rivas, *Topology and inference for Yule trees with multiple states*,
Journal of Mathematical Biology 73 (2016), 1251–1291, https://doi.org/10.1007/s00285-016-0992-6;
numbering of arXiv:1409.2957 (2014), *Topology and inference for multi-type Yule trees* (the version
read), Section 2, p. 4. -/
def branchAt : BinaryTree (Fin 2) → ℕ → Fin 2 → Fin 2 → BinaryTree (Fin 2)
  | .nil, _, _, _ => .nil
  | .node i .nil .nil, 0, a, b => .node i (.node a .nil .nil) (.node b .nil .nil)
  | .node i .nil .nil, _ + 1, _, _ => .node i .nil .nil
  | .node i l r, k, a, b =>
      if k < (leafTypes l).length then .node i (branchAt l k a b) r
      else .node i l (branchAt r (k - (leafTypes l).length) a b)

/-- **Two-type ERM tree from noise.** The tree with `n` leaves of the two-type equal-rates-Markov
model with propagation probabilities `q`, started from a single leaf of type `i₀` and built from a
sequence `W` of noise points in the square `[0, 1] × [0, 1]`; the propagation probability
`q i s` is the probability that a leaf of type `i` receives two new leaves whose types form the
unordered pair `s`. For `n ≥ 1`, write `(u, v)` for the noise point `W n`. The tree with `n + 1`
leaves is obtained from the tree with `n` leaves by turning its leaf at position
`min ⌊u n⌋ (n - 1)`, counting from the left from `0`, into a branch point of the leaf's type `i`
with two new leaves: both of type `0` if `v` is less than the probability that a leaf of type `i`
receives two leaves of type `0`; one of each type, the leaf of type `0` on the left, if `v` is at
least that probability but less than its sum with the probability of one leaf of each type; and
both of type `1` otherwise. For `n = 0` the tree is the initial leaf.

Source: L. Popovic and M. Rivas, *Topology and inference for Yule trees with multiple states*,
Journal of Mathematical Biology 73 (2016), 1251–1291, https://doi.org/10.1007/s00285-016-0992-6;
numbering of arXiv:1409.2957 (2014), *Topology and inference for multi-type Yule trees* (the version
read), Section 2, p. 4. -/
noncomputable def typedERMTree {Ω : Type*} (q : Fin 2 → Sym2 (Fin 2) → ℝ) (i₀ : Fin 2)
    (W : ℕ → Ω → unitInterval × unitInterval) : ℕ → Ω → BinaryTree (Fin 2)
  | 0, _ => .node i₀ .nil .nil
  | 1, _ => .node i₀ .nil .nil
  | n + 2, ω =>
      let T := typedERMTree q i₀ W (n + 1) ω
      let m := (leafTypes T).length
      let k := min ⌊((W (n + 1) ω).1 : ℝ) * m⌋₊ (m - 1)
      let i := (leafTypes T).getD k 0
      let v : ℝ := (W (n + 1) ω).2
      if v < q i s(0, 0) then branchAt T k 0 0
      else if v < q i s(0, 0) + q i s(0, 1) then branchAt T k 0 1
      else branchAt T k 1 1

/-- **Typed cherry count.** The number of cherries of type `(i, s)` in `T`: branch points of
type `i` whose two children are leaves whose types form the unordered pair `s`.

Source: L. Popovic and M. Rivas, *Topology and inference for Yule trees with multiple states*,
Journal of Mathematical Biology 73 (2016), 1251–1291, https://doi.org/10.1007/s00285-016-0992-6;
numbering of arXiv:1409.2957 (2014), *Topology and inference for multi-type Yule trees* (the version
read), Section 2, p. 4 (Figure 1) and Section 2.1. -/
def cherryCount : BinaryTree (Fin 2) → Fin 2 → Sym2 (Fin 2) → ℕ
  | .node k (.node a .nil .nil) (.node b .nil .nil), i, s =>
      if k = i ∧ s(a, b) = s then 1 else 0
  | .node _ l r, i, s => cherryCount l i s + cherryCount r i s
  | .nil, _, _ => 0

/-- **Typed pendant count.** The number of pendants of type `(i, j)` in `T`: leaves of type `j`
that are not in a cherry, that is, whose sibling is not a leaf, and whose parent has type `i`.

Source: L. Popovic and M. Rivas, *Topology and inference for Yule trees with multiple states*,
Journal of Mathematical Biology 73 (2016), 1251–1291, https://doi.org/10.1007/s00285-016-0992-6;
numbering of arXiv:1409.2957 (2014), *Topology and inference for multi-type Yule trees* (the version
read), Section 2, p. 4 (Figure 1) and Section 2.3, p. 11. -/
def pendantCount : BinaryTree (Fin 2) → Fin 2 → Fin 2 → ℕ
  | .node _ (.node _ .nil .nil) (.node _ .nil .nil), _, _ => 0
  | .node k (.node a .nil .nil) r, i, j =>
      (if k = i ∧ a = j then 1 else 0) + pendantCount r i j
  | .node k l (.node b .nil .nil), i, j =>
      pendantCount l i j + (if k = i ∧ b = j then 1 else 0)
  | .node _ l r, i, j => pendantCount l i j + pendantCount r i j
  | .nil, _, _ => 0

/-- **Vector of typed cherry and pendant counts.** The vector `X` of the numbers of cherries of
each of the six cherry types and of pendants of each of the four pendant types of a typed binary
tree. Its coordinates are indexed by the cherry types, the pairs `(i, s)` of a branch-point type
`i` and an unordered pair `s` of leaf types, and by the pendant types, the pairs `(i, j)` of a
parent type `i` and a leaf type `j`.

Source: L. Popovic and M. Rivas, *Topology and inference for Yule trees with multiple states*,
Journal of Mathematical Biology 73 (2016), 1251–1291, https://doi.org/10.1007/s00285-016-0992-6;
numbering of arXiv:1409.2957 (2014), *Topology and inference for multi-type Yule trees* (the version
read), Section 2.3, p. 11. -/
noncomputable def countVector (T : BinaryTree (Fin 2)) :
    EuclideanSpace ℝ ((Fin 2 × Sym2 (Fin 2)) ⊕ (Fin 2 × Fin 2)) :=
  WithLp.toLp 2 (Sum.elim (fun c => (cherryCount T c.1 c.2 : ℝ))
    (fun p => (pendantCount T p.1 p.2 : ℝ)))

/-- **Limit of the typed counts per leaf.** For propagation probabilities `q`, write `qᵢ(s)` for
the probability that a leaf of type `i` receives two new leaves whose types form the unordered
pair `s`, and `qᵢ(00)` and `qᵢ(01)` when `s` consists of two types `0`, respectively of the types
`0` and `1`. With `c₁ = 2 q₀(00) + q₀(01)`, `c₂ = 2 q₁(00) + q₁(01)` and `D = 2 - c₁ + c₂`, this
is the vector `v₁` whose coordinate for cherries of type `(0, s)` is `q₀(s) c₂ / (3 D)`, for
cherries of type `(1, s)` is `q₁(s) (2 - c₁) / (3 D)`, for pendants of type `(0, 0)` is
`c₁ c₂ / (6 D)`, for pendants of types `(0, 1)` and `(1, 0)` is `(2 - c₁) c₂ / (6 D)`, and for
pendants of type `(1, 1)` is `(2 - c₁) (2 - c₂) / (6 D)`.

Source: L. Popovic and M. Rivas, *Topology and inference for Yule trees with multiple states*,
Journal of Mathematical Biology 73 (2016), 1251–1291, https://doi.org/10.1007/s00285-016-0992-6;
numbering of arXiv:1409.2957 (2014), *Topology and inference for multi-type Yule trees* (the version
read), Theorem 2.6, p. 11, and the vector `v₁` in its proof, p. 12. -/
noncomputable def countLimit (q : Fin 2 → Sym2 (Fin 2) → ℝ) :
    EuclideanSpace ℝ ((Fin 2 × Sym2 (Fin 2)) ⊕ (Fin 2 × Fin 2)) :=
  let c₁ := 2 * q 0 s(0, 0) + q 0 s(0, 1)
  let c₂ := 2 * q 1 s(0, 0) + q 1 s(0, 1)
  WithLp.toLp 2 (Sum.elim
    (fun c => (if c.1 = 0 then q 0 c.2 * c₂ else q 1 c.2 * (2 - c₁)) / (3 * (2 - c₁ + c₂)))
    (fun p => (if p.1 = 0 then (if p.2 = 0 then c₁ * c₂ else (2 - c₁) * c₂)
      else (if p.2 = 0 then (2 - c₁) * c₂ else (2 - c₁) * (2 - c₂))) / (6 * (2 - c₁ + c₂))))

/-- **Condition (∗): every cherry type leads to every cherry type.** A cherry type is a pair
`(i, s)` of a branch-point type `i` and an unordered pair `s` of leaf types. A cherry of type
`(i, s)` leads in one step to a cherry of type `(j, t)` when `j` is one of the leaf types in `s`
and the propagation probability that a leaf of type `j` receives two new leaves whose types form
`t` is positive: branching at its leaf of type `j` can then attach a cherry of type `(j, t)`. The
condition holds when each of the six cherry types leads to each of them in finitely many steps.
The source's Remark 2.7 relaxes the condition to the cherry types that can appear; this condition
does not.

Source: L. Popovic and M. Rivas, *Topology and inference for Yule trees with multiple states*,
Journal of Mathematical Biology 73 (2016), 1251–1291, https://doi.org/10.1007/s00285-016-0992-6;
numbering of arXiv:1409.2957 (2014), *Topology and inference for multi-type Yule trees* (the version
read), Theorem 2.6 and Remark 2.7, p. 11. -/
def CherriesCommunicate (q : Fin 2 → Sym2 (Fin 2) → ℝ) : Prop :=
  ∀ a b : Fin 2 × Sym2 (Fin 2),
    Relation.ReflTransGen (fun x y : Fin 2 × Sym2 (Fin 2) => y.1 ∈ x.2 ∧ 0 < q y.1 y.2) a b

open Set


private noncomputable def leafIndex (m : ℕ) (u : unitInterval) : ℕ :=
  min ⌊(u : ℝ) * m⌋₊ (m - 1)

private lemma leafIndex_lt {m : ℕ} (hm : 0 < m) (u : unitInterval) : leafIndex m u < m :=
  (min_le_right ..).trans_lt (by omega)

private lemma integrable_gate {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {p : A → Prop} [DecidablePred p] (hp : MeasurableSet {x | p x}) (a : ℝ) :
    Integrable (fun x => if p x then a else 0) μ := by
  apply Integrable.of_bound
    (Measurable.ite hp measurable_const measurable_const).aestronglyMeasurable ‖a‖
  exact ae_of_all _ fun x => by split_ifs <;> simp

private lemma uniform_threshold (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    (∫ v : unitInterval, if (v : ℝ) < p then (1 : ℝ) else 0) = p := by
  let x : unitInterval := ⟨p, hp⟩
  change (∫ v : unitInterval, (Iio x).indicator (fun _ => (1 : ℝ)) v) = p
  simp [Measure.real, ENNReal.toReal_ofReal hp.1, x]

private lemma uniform_index_avg {m : ℕ} (hm : 0 < m) (f : ℕ → ℝ) :
    (∫ u : unitInterval, f (leafIndex m u)) = (∑ k ∈ Finset.range m, f k) / m :=
  (typed_split_draw_laws (fun _ _ => 0) m hm).1 f

private lemma sum_pairs (f : Sym2 (Fin 2) → ℝ) :
    ∑ s, f s = f s(0, 0) + f s(0, 1) + f s(1, 1) := by
  have h : (Finset.univ : Finset (Sym2 (Fin 2))) = {s(0, 0), s(0, 1), s(1, 1)} := by decide
  rw [h]
  simp [Finset.sum_insert, add_assoc, show s((0 : Fin 2), 0) ≠ s(0, 1) by decide,
    show s((0 : Fin 2), 0) ≠ s(1, 1) by decide, show s((0 : Fin 2), 1) ≠ s(1, 1) by decide]


private lemma branch_ne_nil {T : BinaryTree (Fin 2)} (h : T ≠ .nil) (k) (a b : Fin 2) :
    branchAt T k a b ≠ .nil := by
  fun_induction branchAt T k a b <;> simp_all

private lemma leaves_node {j : Fin 2} {l r : BinaryTree (Fin 2)} (h : l ≠ .nil ∨ r ≠ .nil) :
    leafTypes (.node j l r) = leafTypes l ++ leafTypes r := by
  cases l <;> cases r <;> simp_all [leafTypes]

private lemma leafTypes_branch (T : BinaryTree (Fin 2)) (k : ℕ) (a b : Fin 2)
    (hk : k < (leafTypes T).length) :
    leafTypes (branchAt T k a b) =
      (leafTypes T).take k ++ [a, b] ++ (leafTypes T).drop (k + 1) := by
  fun_induction branchAt T k a b with
  | case1 => simp [leafTypes] at hk
  | case2 => rfl
  | case3 => simp [leafTypes] at hk
  | case4 i l r k a b h0 hs hl ih =>
    have hl' : l ≠ .nil := by rintro rfl; simp [leafTypes] at hl
    rw [leaves_node (Or.inl (branch_ne_nil hl' k a b)), ih hl, leaves_node (Or.inl hl'),
      List.take_append_of_le_length hl.le, List.drop_append_of_le_length hl, List.append_assoc]
  | case5 i l r k a b h0 hs hl ih =>
    have hnr : l ≠ .nil ∨ r ≠ .nil := by
      by_contra! h
      cases k with
      | zero => exact h0 rfl h.1 h.2
      | succ k => exact hs k rfl h.1 h.2
    rw [leaves_node hnr, List.length_append] at hk
    have hr : r ≠ .nil := by rintro rfl; simp [leafTypes] at hk; omega
    rw [leaves_node (Or.inr (branch_ne_nil hr _ a b)), ih (by omega), leaves_node hnr,
      List.take_append, List.drop_append]
    simp [List.take_of_length_le (by omega : (leafTypes l).length ≤ k),
      List.drop_of_length_le (by omega : (leafTypes l).length ≤ k + 1), List.append_assoc,
      show k + 1 - (leafTypes l).length = k - (leafTypes l).length + 1 by omega]

private abbrev LeafList := List (Fin 2)
private abbrev Square := unitInterval × unitInterval
private abbrev Propagation := Fin 2 → Sym2 (Fin 2) → ℝ

private local instance instMeasurableLeafList : MeasurableSpace LeafList := ⊤
private local instance instMeasurableSingletonLeafList : MeasurableSingletonClass LeafList :=
  ⟨fun _ => trivial⟩

private noncomputable def offspring (q : Propagation) (i : Fin 2) (v : unitInterval) : LeafList :=
  if (v : ℝ) < q i s(0, 0) then [0, 0]
  else if (v : ℝ) < q i s(0, 0) + q i s(0, 1) then [0, 1] else [1, 1]

private noncomputable def nextLeaves (q : Propagation) (L : LeafList) (z : Square) : LeafList :=
  let k := leafIndex L.length z.1
  L.take k ++ offspring q (L.getD k 0) z.2 ++ L.drop (k + 1)

private lemma length_offspring (q : Propagation) (i v) : (offspring q i v).length = 2 := by
  unfold offspring; split_ifs <;> rfl

private lemma length_nextLeaves (q : Propagation) {L : LeafList} (hL : 0 < L.length) (z) :
    (nextLeaves q L z).length = L.length + 1 := by
  have hk := leafIndex_lt hL z.1
  simp only [nextLeaves, List.length_append, List.length_take, length_offspring, List.length_drop,
    min_eq_left hk.le]
  omega

private lemma measurable_nextLeaves (q : Propagation) :
    Measurable (fun p : LeafList × Square => nextLeaves q p.1 p.2) := by
  apply measurable_from_prod_countable_right
  intro L
  let k (z : Square) := leafIndex L.length z.1
  have hk : Measurable k := by unfold k leafIndex; fun_prop
  have hi : Measurable (fun z => L.getD (k z) 0) :=
    (measurable_of_countable (fun k => L.getD k 0)).comp hk
  have hp (s : Sym2 (Fin 2)) : Measurable (fun z => q (L.getD (k z) 0) s) :=
    (measurable_of_countable (fun i => q i s)).comp hi
  have hcut (xs : LeafList) : Measurable (fun z => L.take (k z) ++ xs ++ L.drop (k z + 1)) :=
    (measurable_of_countable (fun k => L.take k ++ xs ++ L.drop (k + 1))).comp hk
  change Measurable fun z => L.take (k z) ++ offspring q (L.getD (k z) 0) z.2 ++ L.drop (k z + 1)
  unfold offspring
  have he (k : ℕ) (p r : Prop) [Decidable p] [Decidable r] :
      L.take k ++ (if p then [0, 0] else if r then [0, 1] else [1, 1]) ++ L.drop (k + 1) =
      (if p then L.take k ++ [0, 0] ++ L.drop (k + 1)
        else if r then L.take k ++ [0, 1] ++ L.drop (k + 1)
        else L.take k ++ [1, 1] ++ L.drop (k + 1)) := by split_ifs <;> rfl
  simp_rw [he]
  exact Measurable.ite (measurableSet_lt (by fun_prop) (hp _)) (hcut _)
    (Measurable.ite (measurableSet_lt (by fun_prop) ((hp _).add (hp _))) (hcut _) (hcut _))

private noncomputable def history (q : Propagation) (i : Fin 2) :
    (n : ℕ) → (Fin n → Square) → LeafList
  | 0, _ => [i]
  | n + 1, w => nextLeaves q (history q i n (fun j => w j.castSucc)) (w (Fin.last n))

private lemma history_measurable (q : Propagation) (i : Fin 2) (n : ℕ) :
    Measurable (history q i n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let cut (w : Fin (n + 1) → Square) (j : Fin n) := w j.castSucc
    have hc : Measurable cut := Measurable.of_eval fun j => measurable_pi_apply j.castSucc
    have hl := (ih.comp hc).prodMk (measurable_pi_apply (Fin.last n))
    change Measurable ((fun p : LeafList × Square => nextLeaves q p.1 p.2) ∘
      (fun w => (history q i n (cut w), w (Fin.last n))))
    exact (measurable_nextLeaves q).comp hl

private lemma history_length (q : Propagation) (i : Fin 2) (n) (w) :
    (history q i n w).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [history, length_nextLeaves, ih]; simp [ih]

private lemma history_eq_leaves {Ω : Type*} (q : Propagation) (i : Fin 2) (W : ℕ → Ω → Square)
    (n : ℕ) (ω : Ω) : leafTypes (typedERMTree q i W (n + 1) ω) =
      history q i n (fun j => W (j.val + 1) ω) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlen : (leafTypes (typedERMTree q i W (n + 1) ω)).length = n + 1 := ih ▸ history_length ..
    have hk := leafIndex_lt (m := (leafTypes (typedERMTree q i W (n + 1) ω)).length)
      (by omega) (W (n + 1) ω).1
    rw [history]
    change leafTypes (typedERMTree q i W (n + 2) ω) = nextLeaves q _ (W (n + 1) ω)
    simp only [Fin.val_castSucc]
    rw [← ih, typedERMTree]
    unfold nextLeaves offspring leafIndex
    dsimp only
    split_ifs <;> exact leafTypes_branch _ _ _ _ hk

private abbrev zeros (L : LeafList) : ℝ := (L.count 0 : ℝ)
private def childrenMean (q : Propagation) (i : Fin 2) := 2 * q i s(0, 0) + q i s(0, 1)

private lemma prob_bounds {q : Propagation} (hq : ∀ i s, 0 ≤ q i s)
    (hsum : ∀ i, ∑ s, q i s = 1) (i : Fin 2) :
    q i s(0, 0) ∈ Icc (0 : ℝ) 1 ∧ q i s(0, 0) + q i s(0, 1) ∈ Icc (0 : ℝ) 1 := by
  have h := hsum i
  rw [sum_pairs] at h
  have h0 := hq i s(0, 0)
  have h1 := hq i s(0, 1)
  have h2 := hq i s(1, 1)
  exact ⟨⟨h0, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma bounded_zeros_next (q : Propagation) (L : LeafList) (hL : 0 < L.length) (z) :
    ‖zeros (nextLeaves q L z)‖ ≤ L.length + 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ zeros _)]
  exact_mod_cast (List.count_le_length (a := (0 : Fin 2))).trans_eq (length_nextLeaves q hL z)

private lemma zeros_next (q : Propagation) (L : LeafList) (hL : 0 < L.length) (z : Square) :
    let k := leafIndex L.length z.1
    let i := L.getD k 0
    zeros (nextLeaves q L z) = zeros L - (if i = 0 then 1 else 0) + zeros (offspring q i z.2) := by
  dsimp only
  let k := leafIndex L.length z.1
  have hk := leafIndex_lt hL z.1
  have h := congrArg (List.count (0 : Fin 2)) (L.take_append_drop k)
  rw [List.drop_eq_getElem_cons hk, List.count_append, List.count_cons] at h
  simp only [nextLeaves, zeros, List.count_append, Nat.cast_add, List.getD_eq_getElem L 0 hk]
  change _ + (↑((offspring _ _ _).count 0) : ℝ) + _ = _
  simp only [beq_iff_eq] at h
  by_cases he : L[leafIndex L.length z.1] = 0
  · simp only [he, ↓reduceIte, k] at h ⊢
    have hc := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at hc
    linarith
  · simp only [he, ↓reduceIte, add_zero, sub_zero, k] at h ⊢
    have hc := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at hc
    linarith

private lemma sum_getD (L : LeafList) (f : Fin 2 → ℝ) :
    ∑ k ∈ Finset.range L.length, f (L.getD k 0) =
      zeros L * f 0 + (L.length - zeros L) * f 1 := by
  induction L with
  | nil => simp [zeros]
  | cons i L ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, Nat.cast_succ]
    fin_cases i <;> simp [zeros] <;> ring

private lemma mean_next {q : Propagation} (hq : ∀ i s, 0 ≤ q i s) (hsum : ∀ i, ∑ s, q i s = 1)
    (L : LeafList) (hL : 0 < L.length) :
    (∫ z : Square, zeros (nextLeaves q L z)) = childrenMean q 1 +
      (1 + (childrenMean q 0 - childrenMean q 1 - 1) / L.length) * zeros L := by
  have hm := (measurable_nextLeaves q).comp (measurable_prodMk_left (β := Square) (x := L))
  have hmeas : Measurable (fun z : Square => zeros (nextLeaves q L z)) :=
    (measurable_of_countable zeros).comp hm
  have hint := Integrable.of_bound hmeas.aestronglyMeasurable _
    (ae_of_all volume (bounded_zeros_next q L hL))
  rw [show (volume : Measure Square) = volume.prod volume from rfl, integral_prod _ hint]
  let f (i : Fin 2) := zeros L - (if i = 0 then 1 else 0) + childrenMean q i
  have hinner (u : unitInterval) : (∫ v : unitInterval, zeros (nextLeaves q L (u, v))) =
      f (L.getD (leafIndex L.length u) 0) := by
    let i := L.getD (leafIndex L.length u) 0
    have h01 := hq i s(0, 1)
    let ind (p : ℝ) (v : unitInterval) : ℝ := if (v : ℝ) < p then 1 else 0
    have hi (p : ℝ) : Integrable (ind p) := by
      exact integrable_gate (measurableSet_lt measurable_subtype_coe (measurable_const (a := p))) 1
    have he (v : unitInterval) : zeros (nextLeaves q L (u, v)) =
        (zeros L - (if i = 0 then 1 else 0)) +
        (ind (q i s(0, 0)) v + ind (q i s(0, 0) + q i s(0, 1)) v) := by
      rw [zeros_next q L hL]
      change _ + zeros (offspring q i v) = _
      congr 1
      unfold offspring ind
      split_ifs <;> first | (exfalso; linarith) | norm_num [zeros]
    simp_rw [he]
    rw [integral_add (g := fun v => ind (q i s(0, 0)) v + ind (q i s(0, 0) + q i s(0, 1)) v)
      (integrable_const _) ((hi _).add (hi _)), integral_add (hi _) (hi _), integral_const,
      uniform_threshold _ (prob_bounds hq hsum i).1,
      uniform_threshold _ (prob_bounds hq hsum i).2]
    simp [f, i, childrenMean]; ring
  simp_rw [hinner]
  rw [uniform_index_avg hL (fun k => f (L.getD k 0)), sum_getD]
  simp [f]
  field_simp [show (L.length : ℝ) ≠ 0 by exact_mod_cast hL.ne']
  ring

private lemma mean_step {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → Ω → Square) (hW : iIndepFun W P) (hunif : ∀ n, HasLaw (W n) volume P)
    {q : Propagation} (hq : ∀ i s, 0 ≤ q i s) (hsum : ∀ i, ∑ s, q i s = 1)
    (i : Fin 2) (n : ℕ) :
    let M (k : ℕ) := ∫ ω, zeros (leafTypes (typedERMTree q i W k ω)) ∂P
    M (n + 2) = childrenMean q 1 +
      (1 + (childrenMean q 0 - childrenMean q 1 - 1) / (n + 1 : ℕ)) * M (n + 1) := by
  let S := Fin n → Square
  let H (ω : Ω) (j : Fin n) := W (j.val + 1) ω
  let μ : Measure S := Measure.pi (fun _ => volume)
  have hH : HasLaw H μ P := (hW.precomp (g := fun j : Fin n => j.val + 1)
    (by intro j k h; exact Fin.ext (Nat.succ.inj h))).hasLaw_pi (fun _ => hunif _)
  have hInd : IndepFun H (W (n + 1)) P := by
    let A := Finset.range (n + 1)
    let B : Finset ℕ := {n + 1}
    have hAB : Disjoint A B := Finset.disjoint_singleton_right.mpr Finset.notMem_range_self
    have h := hW.indepFun_finset₀ A B hAB (fun t => (hunif t).aemeasurable)
    let π₁ (x : A → Square) (j : Fin n) := x ⟨j + 1, Finset.mem_range.mpr (by omega)⟩
    let π₂ (x : B → Square) := x ⟨n + 1, Finset.mem_singleton_self _⟩
    have h₁ : Measurable π₁ := Measurable.of_eval fun j => measurable_pi_apply _
    have h₂ : Measurable π₂ := measurable_pi_apply _
    exact h.comp h₁ h₂
  have hpair := hInd.hasLaw_prod hH (hunif (n + 1))
  let L : S → LeafList := history q i n
  let F (p : S × Square) := zeros (nextLeaves q (L p.1) p.2)
  have hL (w) : (L w).length = n + 1 := history_length q i n w
  have hf₁ : Measurable (fun p : S × Square => L p.1) :=
    (history_measurable q i n).comp measurable_fst
  have hf₂ := (measurable_nextLeaves q).comp (hf₁.prodMk (measurable_snd (α := S) (β := Square)))
  have hF : Measurable F := (measurable_of_countable zeros).comp hf₂
  have hFI : Integrable F (μ.prod volume) := by
    apply Integrable.of_bound hF.aestronglyMeasurable ((n : ℝ) + 1 + 1)
    apply ae_of_all; rintro ⟨w, z⟩
    simpa [F, hL] using bounded_zeros_next q (L w) (by simp [hL]) z
  let G (w : S) := zeros (L w)
  have hG : Measurable G := (measurable_of_countable zeros).comp (history_measurable q i n)
  have hGI : Integrable G μ := by
    apply Integrable.of_bound hG.aestronglyMeasurable ((n : ℝ) + 1)
    apply ae_of_all; intro w
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ G w)]
    exact_mod_cast (List.count_le_length (a := (0 : Fin 2))).trans_eq (hL w)
  dsimp only
  simp_rw [history_eq_leaves]
  change (∫ ω, (F ∘ (fun ω => (H ω, W (n + 1) ω))) ω ∂P) = _ + _ * ∫ ω, (G ∘ H) ω ∂P
  rw [hpair.integral_comp (f := F) hF.aestronglyMeasurable,
    hH.integral_comp (f := G) hG.aestronglyMeasurable,
    integral_prod _ hFI]
  change (∫ w, (∫ z : Square, zeros (nextLeaves q (L w) z)) ∂μ) = _
  have he (w : S) := mean_next hq hsum (L w) (by simp [hL])
  simp_rw [he, hL]
  rw [integral_add (integrable_const _) (hGI.const_mul _), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  rfl

private lemma gamma_mean_of_recursion (u : ℕ → ℝ) (b d : ℝ) (hd : -2 < d) (hD : d < 2)
    (hstep : ∀ k : ℕ, 2 ≤ k → u (k + 1) = b + (1 + (d - 1) / k) * u k)
    (n : ℕ) (hn : 3 ≤ n) :
    u n = b * n / (2 - d) - (2 * b - (2 - d) * u 2) * Real.Gamma (n - 1 + d) /
      ((2 - d) * Real.Gamma (d + 1) * Real.Gamma n) := by
  have hD' : 2 - d ≠ 0 := by linarith
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show 3 = 2 + 1 from rfl, hstep 2 le_rfl]
    norm_num only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    rw [show (2 : ℝ) + d = (d + 1) + 1 by ring,
      show Real.Gamma 3 = 2 by simp]
    by_cases h : d = -1
    · subst d; norm_num [Real.Gamma_zero]
    · have hd1 : d + 1 ≠ 0 := by grind
      have hg : Real.Gamma (d + 1) ≠ 0 := by
        apply Real.Gamma_ne_zero
        intro m hm
        cases m with
        | zero => exact hd1 (by simpa using hm)
        | succ m => push_cast at hm; linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [Real.Gamma_add_one hd1]
      field_simp
      ring
  | succ n hn ih =>
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    rw [hstep _ (by omega), ih, Nat.cast_succ,
      show (n : ℝ) + 1 - 1 + d = (n - 1 + d) + 1 by ring,
      Real.Gamma_add_one (by linarith : (n : ℝ) - 1 + d ≠ 0), Real.Gamma_add_one hn0]
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp [hD', hn0]
    ring

/-- The exact expected number of type-zero leaves from size three onward, for independent
uniform noise and normalized nonnegative propagation rows whose offspring means differ by
neither `2` nor `-2`.

Source: [L. Popovic and M. Rivas, *Topology and inference for Yule trees with multiple states*
(arXiv:1409.2957, Lemma 2.1, p. 5)][popovicRivas2016] (not read; unverified). -/
public theorem expected_type_zero_leaves {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ℕ → Ω → unitInterval × unitInterval)
    (hW : iIndepFun W P) (hunif : ∀ n, HasLaw (W n) volume P)
    (q : Fin 2 → Sym2 (Fin 2) → ℝ) (hq : ∀ i s, 0 ≤ q i s) (hsum : ∀ i, ∑ s, q i s = 1)
    (i₀ : Fin 2) :
    let T := typedERMTree q i₀ W
    let c₁ := 2 * q 0 s(0, 0) + q 0 s(0, 1)
    let c₂ := 2 * q 1 s(0, 0) + q 1 s(0, 1)
    c₁ - c₂ ≠ 2 → c₁ - c₂ ≠ -2 → ∀ n : ℕ, 3 ≤ n →
      ∫ ω, ((leafTypes (T n ω)).count 0 : ℝ) ∂P =
        c₂ * n / (2 - c₁ + c₂) -
          (2 * c₂ - (2 - c₁ + c₂) * (if i₀ = 0 then c₁ else c₂)) *
              Real.Gamma (n - 1 + c₁ - c₂) /
            ((2 - c₁ + c₂) * Real.Gamma (c₁ - c₂ + 1) * Real.Gamma n) := by
  intro T c₁ c₂ hp hm n hn
  let M (k : ℕ) := ∫ ω, zeros (leafTypes (T k ω)) ∂P
  have hc (j) : 0 ≤ childrenMean q j ∧ childrenMean q j ≤ 2 := by
    have h := hsum j
    rw [sum_pairs] at h
    dsimp [childrenMean]
    constructor <;> linarith [hq j s(0, 0), hq j s(0, 1), hq j s(1, 1)]
  have hc₁ : 0 ≤ c₁ ∧ c₁ ≤ 2 := hc 0
  have hc₂ : 0 ≤ c₂ ∧ c₂ ≤ 2 := hc 1
  have hs (k : ℕ) (hk : 1 ≤ k) : M (k + 1) = c₂ + (1 + (c₁ - c₂ - 1) / k) * M k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact mean_step P W hW hunif hq hsum i₀ m
  have hinit : M 2 = if i₀ = 0 then c₁ else c₂ := by
    rw [hs 1 (by decide)]
    have h1 : M 1 = if i₀ = 0 then 1 else 0 := by
      by_cases h : i₀ = 0 <;> simp [M, T, typedERMTree, leafTypes, zeros, h]
    rw [h1]; split_ifs <;> ring
  have H := gamma_mean_of_recursion M c₂ (c₁ - c₂) (by grind) (by grind)
    (fun k hk => hs k (by omega)) n hn
  rw [hinit] at H
  rwa [show 2 - (c₁ - c₂) = 2 - c₁ + c₂ by ring, ← add_sub_assoc] at H

private lemma cherryWeight_pos (q : Fin 2 → Sym2 (Fin 2) → ℝ)
    (hcomm : CherriesCommunicate q) (hsum : ∀ i, ∑ s, q i s = 1) :
    0 < 2 - (2 * q 0 s(0, 0) + q 0 s(0, 1)) ∧ 0 < 2 * q 1 s(0, 0) + q 1 s(0, 1) := by
  have hpos (i : Fin 2) (s : Sym2 (Fin 2)) : 0 < q i s := by
    obtain ⟨j, hj⟩ := exists_ne i
    rcases (hcomm (j, s) (i, s)).cases_tail with h | ⟨_, _, _, h⟩
    · exact (hj (congrArg Prod.fst h).symm).elim
    · exact h
  have h := hsum 0
  rw [sum_pairs] at h
  constructor
  · linarith [hpos 0 s(0, 1), hpos 0 s(1, 1)]
  · linarith [hpos 1 s(0, 0), hpos 1 s(0, 1)]

/-- If both propagation rows are normalized, all cherry types communicate, and the normalized
count vector converges to `countLimit q`, then the total cherry density tends to `1 / 3` and
within-parent cherry proportions recover the two propagation rows. -/
public theorem cherry_limits_of_count_vector {q : Fin 2 → Sym2 (Fin 2) → ℝ}
    (hsum : ∀ i, ∑ s, q i s = 1) (hcomm : CherriesCommunicate q)
    (T : ℕ → BinaryTree (Fin 2))
    (hT : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • countVector (T n)) atTop (𝓝 (countLimit q))) :
    Tendsto (fun n : ℕ => (∑ i, ∑ s, (cherryCount (T n) i s : ℝ)) / n) atTop (𝓝 (1 / 3)) ∧
      ∀ i s, Tendsto (fun n : ℕ =>
        (cherryCount (T n) i s : ℝ) / ∑ t, (cherryCount (T n) i t : ℝ)) atTop (𝓝 (q i s)) := by
  let a := 2 - (2 * q 0 s(0, 0) + q 0 s(0, 1))
  let b := 2 * q 1 s(0, 0) + q 1 s(0, 1)
  let r (i : Fin 2) := (if i = 0 then b else a) / (3 * (a + b))
  obtain ⟨ha, hb⟩ : 0 < a ∧ 0 < b := cherryWeight_pos q hcomm hsum
  have hr (i) : 0 < r i := by dsimp [r]; split <;> positivity
  have hc (i : Fin 2) (s : Sym2 (Fin 2)) :
      Tendsto (fun n : ℕ => (cherryCount (T n) i s : ℝ) / n) atTop (𝓝 (q i s * r i)) := by
    have h := ((PiLp.continuous_apply 2 _ (Sum.inl (i, s))).tendsto (countLimit q)).comp hT
    change Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (cherryCount (T n) i s : ℝ)) atTop
      (𝓝 ((if i = 0 then q 0 s * b else q 1 s * a) / (3 * (a + b)))) at h
    have he : (if i = 0 then q 0 s * b else q 1 s * a) / (3 * (a + b)) = q i s * r i := by
      fin_cases i <;> simp [r, mul_div_assoc]
    rw [he] at h
    simpa only [div_eq_inv_mul] using h
  have ht (i : Fin 2) : Tendsto (fun n : ℕ => (∑ s, (cherryCount (T n) i s : ℝ)) / n)
      atTop (𝓝 (r i)) := by
    simpa only [← Finset.sum_div, ← Finset.sum_mul, hsum, one_mul] using
      tendsto_finsetSum Finset.univ (fun s _ => hc i s)
  constructor
  · have h := tendsto_finsetSum Finset.univ (fun i _ => ht i)
    have hsumr : ∑ i, r i = 1 / 3 := by
      simp [Fin.sum_univ_two, r]
      field_simp [show a + b ≠ 0 by positivity]
      ring
    simpa only [← Finset.sum_div, hsumr] using h
  · intro i s
    have h := (hc i s).div (ht i) (hr i).ne'
    rw [mul_div_cancel_right₀ _ (hr i).ne'] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_div_div_cancel_right₀ (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0) _ _

/-- Split one leaf using the two coordinates of a fresh noise point, as in `typedERMTree`. -/
noncomputable def splitTypedLeaf (q : Fin 2 → Sym2 (Fin 2) → ℝ) (T : BinaryTree (Fin 2))
    (z : unitInterval × unitInterval) : BinaryTree (Fin 2) :=
  let m := (leafTypes T).length
  let k := min ⌊(z.1 : ℝ) * m⌋₊ (m - 1)
  let ab := splitChildren q z.2 ((leafTypes T).getD k 0)
  branchAt T k ab.1 ab.2

private lemma fresh_leaves (q : Propagation) {T : BinaryTree (Fin 2)}
    (h : 0 < (leafTypes T).length) (z : Square) :
    leafTypes (splitTypedLeaf q T z) = nextLeaves q (leafTypes T) z := by
  unfold splitTypedLeaf nextLeaves splitChildren offspring leafIndex
  dsimp only; split_ifs <;> exact leafTypes_branch _ _ _ _ (leafIndex_lt h _)

private lemma drift_leaf {q : Propagation} (hq : ∀ i s, 0 ≤ q i s) (hsum : ∀ i, ∑ s, q i s = 1)
    {T : BinaryTree (Fin 2)} (h : 0 < (leafTypes T).length) :
    (∫ z : Square, zeros (leafTypes (splitTypedLeaf q T z)) - zeros (leafTypes T)) =
      childrenMean q 1 +
        (childrenMean q 0 - childrenMean q 1 - 1) * zeros (leafTypes T) / (leafTypes T).length := by
  let L := leafTypes T
  have hm := (measurable_nextLeaves q).comp (measurable_prodMk_left (β := Square) (x := L))
  have hI : Integrable (fun z : Square => zeros (nextLeaves q (leafTypes T) z)) :=
    Integrable.of_bound ((measurable_of_countable zeros).comp hm).aestronglyMeasurable _
    (ae_of_all volume (bounded_zeros_next q L h))
  simp_rw [fresh_leaves q h]
  rw [integral_sub hI (integrable_const _), integral_const, mean_next hq hsum _ h]
  simp only [probReal_univ, one_smul]; ring

private lemma leaf_bound (q : Propagation) {T : BinaryTree (Fin 2)}
    (ht : 0 < (leafTypes T).length) (z : Square) :
    |zeros (leafTypes (splitTypedLeaf q T z)) - zeros (leafTypes T)| ≤ 2 := by
  rw [fresh_leaves q ht, zeros_next q _ ht]
  have hcount (i v) : zeros (offspring q i v) ≤ 2 := by
    exact_mod_cast (List.count_le_length (a := (0 : Fin 2))).trans_eq (length_offspring q i v)
  have hnon (i v) : 0 ≤ zeros (offspring q i v) := Nat.cast_nonneg _
  let i := (leafTypes T).getD (leafIndex (leafTypes T).length z.1) 0
  rw [abs_le]; split_ifs <;> constructor <;> linarith [hcount i z.2, hnon i z.2]

/-- From any nonempty leaf list, one split adds one leaf and changes the number of type-zero
leaves by at most two. For nonnegative, normalized propagation rows, its expected increment is
`c₂ + (c₁ - c₂ - 1) L / m` at `L` type-zero leaves among `m` leaves. -/
public theorem typed_split_leaf_statistics (q : Fin 2 → Sym2 (Fin 2) → ℝ) (T : BinaryTree (Fin 2))
    (h : 0 < (leafTypes T).length) :
    (∀ z, (leafTypes (splitTypedLeaf q T z)).length = (leafTypes T).length + 1 ∧
      |((leafTypes (splitTypedLeaf q T z)).count 0 : ℝ) - (leafTypes T).count 0| ≤ 2) ∧
    ((∀ i s, 0 ≤ q i s) → (∀ i, ∑ s, q i s = 1) →
      let c₁ := 2 * q 0 s(0, 0) + q 0 s(0, 1)
      let c₂ := 2 * q 1 s(0, 0) + q 1 s(0, 1)
      (∫ z : unitInterval × unitInterval, ((leafTypes (splitTypedLeaf q T z)).count 0 : ℝ) -
        (leafTypes T).count 0) =
          c₂ + (c₁ - c₂ - 1) * (leafTypes T).count 0 / (leafTypes T).length) := by
  refine ⟨fun z => ⟨?_, leaf_bound q h z⟩, fun hq hs => drift_leaf hq hs h⟩
  rw [fresh_leaves q h, length_nextLeaves q h]

section ObservationLaws
open RankedTree (Tree₂ leaf tip CherryPay PendantPay score forkPay cherryAt pendantAt Full)

private lemma obs_tip_some {T : Tree₂} {j : Fin 2} : tip T = some j ↔ T = leaf j := by
  cases T with
  | nil => simp [tip, leaf]
  | node i l r => cases l <;> cases r <;> simp [tip, leaf]

private lemma obs_score_leaf (f : CherryPay) (g : PendantPay) (i : Fin 2) : score f g (leaf i) = 0
    := by
  simp [score, tip, forkPay]

private lemma obs_score_cherry (T : Tree₂) (i s) :
    score (cherryAt i s) 0 T = cherryCount T i s := by
  fun_induction cherryCount T i s with
  | case1 k a b i s h =>
    change forkPay _ _ k (some a) (some b) + score _ _ (leaf a) + score _ _ (leaf b) = _
    simp [obs_score_leaf, forkPay, cherryAt, h]
  | case2 k a b i s h =>
    change forkPay _ _ k (some a) (some b) + score _ _ (leaf a) + score _ _ (leaf b) = _
    simp [obs_score_leaf, forkPay, cherryAt, h]
  | case3 u l r i s hn il ir =>
    rw [score, il, ir, Nat.cast_add]
    cases hl : tip l <;> cases hr : tip r
    all_goals first | exact (hn _ _ (obs_tip_some.mp hl) (obs_tip_some.mp hr)).elim | simp [forkPay]
  | case4 => simp [score]

private lemma obs_score_pendant (T : Tree₂) (i j) :
    score 0 (pendantAt i j) T = pendantCount T i j := by
  fun_induction pendantCount T i j with
  | case1 => simp [score, forkPay, tip]
  | case2 k a r i j hr ih =>
    have hr' : tip r = none := by
      cases h : tip r with
      | none => rfl
      | some j => exact (hr j (obs_tip_some.mp h)).elim
    change forkPay _ _ k (some a) (tip r) + score _ _ (leaf a) + _ = _
    simp [hr', obs_score_leaf, ih, forkPay, pendantAt, apply_ite Nat.cast]
  | case3 k l b i j hl ih =>
    have hl' : tip l = none := by
      cases h : tip l with
      | none => rfl
      | some j => exact (hl j (obs_tip_some.mp h)).elim
    change forkPay _ _ k (tip l) (some b) + _ + score _ _ (leaf b) = _
    simp [hl', obs_score_leaf, ih, forkPay, pendantAt, apply_ite Nat.cast, add_comm]
  | case4 u l r i j _ hl hr il ir =>
    rw [score, il, ir, Nat.cast_add]
    cases h : tip l with
    | some a => exact (hl a (obs_tip_some.mp h)).elim
    | none =>
      cases h' : tip r with
      | some b => exact (hr b (obs_tip_some.mp h')).elim
      | none => simp [forkPay]
  | case5 => simp [score]

private noncomputable local instance instRankedObservations : @RankedTree.Model leafTypes where
  branchAt := branchAt
  cherryCount := cherryCount
  pendantCount := pendantCount
  countLimit := countLimit
  tip_types _ := rfl
  fork_types _ _ _ hl := by cases hl <;> rfl
  tip_split _ _ _ := rfl
  tip_skip _ _ _ _ := rfl
  fork_split i l r k a b hl := by
    have hl' : l ≠ .nil := by cases hl <;> simp
    exact branchAt.eq_4 k a b i l r (fun _ e => (hl' e).elim) (fun _ _ e => (hl' e).elim)
  cherry_observation := obs_score_cherry
  pendant_observation := obs_score_pendant
  equilibrium _ := rfl
  leaf_stats := typed_split_leaf_statistics

private lemma growth_realizes {Ω : Type*} (q : Propagation) (i : Fin 2) (W : ℕ → Ω → Square)
    (n : ℕ) (ω : Ω) : RankedTree.grow q i W n ω = typedERMTree q i W n ω := by
  cases n with
  | zero => rfl
  | succ n =>
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [RankedTree.grow, ih, typedERMTree]
      unfold RankedTree.fresh RankedTree.splitWith RankedTree.kids splitChildren
        RankedTree.leafIndex
      dsimp only; split_ifs <;> rfl

private lemma positive_gap {q : Propagation} (hs : ∀ i, ∑ s, q i s = 1) (h : CherriesCommunicate q)
    :
    0 < 2 - RankedTree.childrenMean q 0 + RankedTree.childrenMean q 1 := by
  obtain ⟨ha, hb⟩ := cherryWeight_pos q h hs
  exact add_pos ha hb

/-- Under communication of the six cherry types, all ten normalized counts converge almost
surely for independent uniform split noise and normalized nonnegative propagation rows. -/
public theorem count_vector_strong_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ℕ → Ω → unitInterval × unitInterval)
    (hW : iIndepFun W P) (hunif : ∀ n, HasLaw (W n) volume P)
    (q : Fin 2 → Sym2 (Fin 2) → ℝ) (hq : ∀ i s, 0 ≤ q i s) (hsum : ∀ i, ∑ s, q i s = 1)
    (i₀ : Fin 2) (hcomm : CherriesCommunicate q) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • countVector (typedERMTree q i₀ W n ω))
      atTop (𝓝 (countLimit q)) := by
  filter_upwards [RankedTree.count_vector_strong_law P W hW hunif q hq hsum i₀ (positive_gap hsum
    hcomm)] with ω h
  apply h.congr; intro n; rw [growth_realizes]; rfl

/-- For communicating, normalized nonnegative propagation rows and independent uniform noise,
cherries have total density `1 / 3` and their within-parent type proportions recover `q`,
simultaneously almost surely. -/
public theorem cherry_density_and_recovery {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ℕ → Ω → unitInterval × unitInterval)
    (hW : iIndepFun W P) (hunif : ∀ n, HasLaw (W n) volume P)
    (q : Fin 2 → Sym2 (Fin 2) → ℝ) (hq : ∀ i s, 0 ≤ q i s) (hsum : ∀ i, ∑ s, q i s = 1)
    (i₀ : Fin 2) (hcomm : CherriesCommunicate q) :
    let T := typedERMTree q i₀ W
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i, ∑ s, (cherryCount (T n ω) i s : ℝ)) / n) atTop
        (𝓝 (1 / 3)) ∧ ∀ i s, Tendsto (fun n : ℕ =>
        (cherryCount (T n ω) i s : ℝ) / ∑ t, (cherryCount (T n ω) i t : ℝ)) atTop (𝓝 (q i s)) := by
  filter_upwards [count_vector_strong_law P W hW hunif q hq hsum i₀ hcomm] with ω hω
  exact cherry_limits_of_count_vector hsum hcomm _ hω


private lemma gaussian_typed_cherries {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ℕ → Ω → Square)
    (hW : iIndepFun W P) (hunif : ∀ n, HasLaw (W n) volume P)
    (q : Propagation) (hq : ∀ i s, 0 ≤ q i s) (hs : ∀ i, ∑ s, q i s = 1)
    (i₀ : Fin 2) (hc : CherriesCommunicate q) (critical : Bool)
    (hρ : if critical then leafExponent q = 1 / 2 else leafExponent q < 1 / 2) :
    let scale (n : ℕ) := if critical then Real.sqrt (n * Real.log n) else Real.sqrt n
    ∃ S, TendstoInDistribution (fun (n : ℕ) ω => (scale n)⁻¹ • (countVector (typedERMTree q i₀ W n
      ω) -
      (n : ℝ) • countLimit q)) atTop id (fun _ => P) (multivariateGaussian 0 S) ∧ Matrix.PosSemidef
        S := by
  obtain ⟨S, h, hS⟩ := RankedTree.gaussian_typed_cherries P W hW hunif q hq hs i₀ (positive_gap hs
    hc) critical hρ
  refine ⟨S, h.congr (fun n => ae_of_all _ (fun ω => ?_)) (ae_of_all _ (fun _ => rfl)), hS⟩
  rw [growth_realizes]; rfl

end ObservationLaws

/-- **Typed cherries in two-type ERM trees: mean, strong law, fluctuations and inference.** Let
`q i s ≥ 0` be propagation probabilities with `∑ s, q i s = 1` for each type `i`, with
`q 0 s(0, 0) ≠ 1` and `q 1 s(1, 1) ≠ 1`, and let `T n` be the two-type ERM tree with `n` leaves
grown from a leaf of type `i₀` with independent uniform noise. Put
`c₁ = 2 q 0 s(0, 0) + q 0 s(0, 1)`, `c₂ = 2 q 1 s(0, 0) + q 1 s(0, 1)` and `D = 2 - c₁ + c₂`.

1. (Mean.) If `c₁ - c₂ ∉ {2, -2}`, then for every `n ≥ 3` the mean number of leaves of type `0` is
   `c₂ n / D - (2 c₂ - D ν₁(2)) Γ(n - 1 + c₁ - c₂) / (D Γ(c₁ - c₂ + 1) Γ(n))`, where
   `ν₁(2) = c₁` if `i₀ = 0` and `ν₁(2) = c₂` if `i₀ = 1`.
2. (Strong law.) Under condition (∗) (`CherriesCommunicate q`), almost surely the vector of
   cherry and pendant counts divided by `n` converges to `countLimit q`; so cherries of type
   `(0, s)` have density `q 0 s c₂ / (3 D)`, cherries of type `(1, s)` density
   `q 1 s (2 - c₁) / (3 D)`, the four pendant types the densities in `countLimit`, and all
   cherries together density `1 / 3`.
3. (Fluctuations.) Under (∗) and `c₁ ≠ c₂`, if `c₁ - c₂ < 3 / 2`, then
   `(X(n) - n countLimit q) / √n` converges in distribution to a centred Gaussian law
   `N(0, Σ)` with some positive semidefinite `Σ`; if `c₁ - c₂ = 3 / 2`, the same holds with
   `√(n log n)` in place of `√n`.
4. (Inference.) Under (∗), almost surely, for each type `i` and pair `s`, the proportion of
   cherries of type `(i, s)` among the cherries with branch point of type `i` converges to
   `q i s`.

Clause 1 uses the denominator `Γ(c₁ - c₂ + 1)`; the source prints `Γ(c₁ - c₂ + 2)`, with which
the formula still satisfies the step of the recursion of its proof but does not give the
recursion's initial value `ν₁(2)` at `n = 2`. With the conventions `Γ(0) = 0` and `x / 0 = 0`,
the formula also covers `c₁ - c₂ = -1`. In clause 3 the source states the critical case with the
scale `n log n`, under which the centred counts tend to `0` by the strong law, and gives the
cherry block of the critical covariance in closed form, which is not restated here; its
statement of the fluctuations lists only `q 0 s(0, 0) ≠ 1`, `q 1 s(1, 1) ≠ 1` and `c₁ ≠ c₂`,
while its proof assumes the conditions of the strong law, as clause 3 does. The source states
clause 4 as an approximation for large trees.

Source: L. Popovic and M. Rivas, *Topology and inference for Yule trees with multiple states*,
Journal of Mathematical Biology 73 (2016), 1251–1291, https://doi.org/10.1007/s00285-016-0992-6;
numbering of arXiv:1409.2957 (2014), *Topology and inference for multi-type Yule trees* (the version
read), Section 2: Lemma 2.1 (p. 5), Theorem 2.6 and Remark 2.7 (p. 11), Theorem 2.9 (p. 13) and
Corollary 2.11 (p. 15). -/
public theorem strong_law_typed_cherries {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → Ω → unitInterval × unitInterval)
    (hW : iIndepFun W P) (hunif : ∀ n, HasLaw (W n) volume P)
    (q : Fin 2 → Sym2 (Fin 2) → ℝ) (hq : ∀ i s, 0 ≤ q i s) (hsum : ∀ i, ∑ s, q i s = 1)
    (hq₀ : q 0 s(0, 0) ≠ 1) (hq₁ : q 1 s(1, 1) ≠ 1) (i₀ : Fin 2) :
    let T := typedERMTree q i₀ W
    let c₁ := 2 * q 0 s(0, 0) + q 0 s(0, 1)
    let c₂ := 2 * q 1 s(0, 0) + q 1 s(0, 1)
    (c₁ - c₂ ≠ 2 → c₁ - c₂ ≠ -2 → ∀ n : ℕ, 3 ≤ n →
      ∫ ω, ((leafTypes (T n ω)).count 0 : ℝ) ∂P =
        c₂ * n / (2 - c₁ + c₂) -
          (2 * c₂ - (2 - c₁ + c₂) * (if i₀ = 0 then c₁ else c₂)) *
              Real.Gamma (n - 1 + c₁ - c₂) /
            ((2 - c₁ + c₂) * Real.Gamma (c₁ - c₂ + 1) * Real.Gamma n)) ∧
    (CherriesCommunicate q → ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • countVector (T n ω)) atTop (𝓝 (countLimit q)) ∧
      Tendsto (fun n : ℕ => (∑ i, ∑ s, (cherryCount (T n ω) i s : ℝ)) / n) atTop
        (𝓝 (1 / 3))) ∧
    (CherriesCommunicate q → c₁ - c₂ ≠ 0 →
      (c₁ - c₂ < 3 / 2 → ∃ S, TendstoInDistribution
          (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • (countVector (T n ω) - (n : ℝ) • countLimit q))
          atTop id (fun _ => P) (multivariateGaussian 0 S) ∧ Matrix.PosSemidef S) ∧
      (c₁ - c₂ = 3 / 2 → ∃ S, TendstoInDistribution
          (fun (n : ℕ) ω => (Real.sqrt (n * Real.log n))⁻¹ •
            (countVector (T n ω) - (n : ℝ) • countLimit q))
          atTop id (fun _ => P) (multivariateGaussian 0 S) ∧ Matrix.PosSemidef S)) ∧
    (CherriesCommunicate q → ∀ᵐ ω ∂P, ∀ i s,
      Tendsto (fun n : ℕ => (cherryCount (T n ω) i s : ℝ) / ∑ t, (cherryCount (T n ω) i t : ℝ))
        atTop (𝓝 (q i s))) := by
  intro T c₁ c₂
  have row (i) : q i s(0, 0) + q i s(0, 1) + q i s(1, 1) = 1 := by
    have hu : (Finset.univ : Finset (Sym2 (Fin 2))) = {s(0, 0), s(0, 1), s(1, 1)} := by decide
    simpa [hu, Sym2.eq_iff, add_assoc] using hsum i
  have p₀ : q 0 s(0, 0) < 1 := lt_of_le_of_ne (by linarith [row 0, hq 0 s(0, 1), hq 0 s(1, 1)]) hq₀
  have p₁ : q 1 s(1, 1) < 1 := lt_of_le_of_ne (by linarith [row 1, hq 1 s(0, 0), hq 1 s(0, 1)]) hq₁
  have h₁ : c₁ < 2 := by dsimp [c₁]; linarith [row 0, hq 0 s(1, 1)]
  have h₂ : 0 < c₂ := by dsimp [c₂]; linarith [row 1, hq 1 s(0, 0)]
  have hd : c₁ - c₂ ≠ 2 := by simpa only [sub_zero] using (sub_lt_sub h₁ h₂).ne
  refine ⟨fun _ => expected_type_zero_leaves P W hW hunif q hq hsum i₀ hd, ?_, ?_, ?_⟩
  · intro hc
    filter_upwards [count_vector_strong_law P W hW hunif q hq hsum i₀ hc,
      cherry_density_and_recovery P W hW hunif q hq hsum i₀ hc] with ω hv hr
    exact ⟨hv, hr.1⟩
  · intro hc _
    constructor
    · intro h
      exact gaussian_typed_cherries P W hW hunif q hq hsum i₀ hc false
        (show c₁ - c₂ - 1 < 1 / 2 by linarith)
    · intro h
      exact gaussian_typed_cherries P W hW hunif q hq hsum i₀ hc true
        (show c₁ - c₂ - 1 = 1 / 2 by linarith)
  · intro hc
    filter_upwards [cherry_density_and_recovery P W hW hunif q hq hsum i₀ hc] with ω hω
    exact hω.2

/-! ### Examples -/

-- The tree of Figure 2 of the source: three leaves of type `0` and two of type `1`, one cherry
-- of type `(1, s(0, 0))`, one of type `(1, s(0, 1))` and one pendant of type `(1, 1)`.
example :
    let T : BinaryTree (Fin 2) :=
      .node 0 (.node 1 (.node 0 .nil .nil) (.node 0 .nil .nil))
        (.node 1 (.node 1 .nil .nil) (.node 1 (.node 0 .nil .nil) (.node 1 .nil .nil)))
    leafTypes T = [0, 0, 1, 0, 1] ∧ cherryCount T 1 s(0, 0) = 1 ∧ cherryCount T 1 s(0, 1) = 1 ∧
      cherryCount T 0 s(0, 0) = 0 ∧ pendantCount T 1 1 = 1 ∧ pendantCount T 0 1 = 0 ∧
      pendantCount T 1 0 = 0 := by
  decide

-- Branching at the second leaf of a cherry with children types `0, 1` attaches a cherry
-- below it and leaves a pendant of type `(1, 0)`.
example :
    branchAt (.node 1 (.node 0 .nil .nil) (.node 1 .nil .nil)) 1 0 0 =
      .node 1 (.node 0 .nil .nil) (.node 1 (.node 0 .nil .nil) (.node 0 .nil .nil)) ∧
    pendantCount
      (.node 1 (.node 0 .nil .nil) (.node 1 (.node 0 .nil .nil) (.node 0 .nil .nil))) 1 0 = 1 := by
  decide

-- Condition (∗) holds when every propagation probability is positive.
example : CherriesCommunicate (fun _ _ => (1 / 3 : ℝ)) := by
  rintro ⟨i, s⟩ ⟨j, t⟩
  induction s using Sym2.ind with
  | h x y =>
    refine Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single (b := (x, s(0, 1))) ⟨Sym2.mem_mk_left x y, by norm_num⟩)
      ⟨?_, by norm_num⟩
    fin_cases j <;> simp

-- Condition (∗) fails when no leaf of type `0` ever receives children of types `0, 1`.
example (q : Fin 2 → Sym2 (Fin 2) → ℝ) (h : q 0 s(0, 1) = 0) : ¬ CherriesCommunicate q := by
  intro hq
  rcases (hq (0, s(0, 0)) (0, s(0, 1))).cases_tail with h' | ⟨c, -, -, hpos⟩
  · simp at h'
  · simp [h] at hpos

-- As stated on all six cherry types, condition (∗) holds exactly when all six propagation
-- probabilities are positive: the last step into a cherry type `(j, t)` needs `q j t > 0`.
example (q : Fin 2 → Sym2 (Fin 2) → ℝ) : CherriesCommunicate q ↔ ∀ i s, 0 < q i s := by
  classical
  refine ⟨fun hq i s => ?_, fun hq => ?_⟩
  · let a : Fin 2 × Sym2 (Fin 2) := if (i, s) = (0, s(0, 0)) then (1, s(0, 0)) else (0, s(0, 0))
    have ha : a ≠ (i, s) := by
      by_cases hb : (i, s) = (0, s(0, 0))
      · simp only [a, hb, ite_true]
        decide
      · simp only [a, hb, ite_false]
        exact fun e => hb e.symm
    rcases (hq a (i, s)).cases_tail with h' | ⟨c, -, -, hpos⟩
    · exact absurd h'.symm ha
    · exact hpos
  · rintro ⟨i, s⟩ ⟨j, t⟩
    induction s using Sym2.ind with
    | h x y =>
      refine Relation.ReflTransGen.tail
        (Relation.ReflTransGen.single (b := (x, s(0, 1))) ⟨Sym2.mem_mk_left x y, hq _ _⟩)
        ⟨?_, hq _ _⟩
      fin_cases j <;> simp

-- With all propagation probabilities `1 / 3`, so `c₁ = c₂ = 1`, the cherry density of each
-- cherry type is `1 / 18` and the density of pendants of type `(0, 0)` is `1 / 12`.
example :
    countLimit (fun _ _ => (1 / 3 : ℝ)) (Sum.inl (0, s(0, 0))) = 1 / 18 ∧
    countLimit (fun _ _ => (1 / 3 : ℝ)) (Sum.inr (0, 0)) = 1 / 12 := by
  norm_num [countLimit]

end WantedExt.Biology.TypedCherryStrongLawWanted
