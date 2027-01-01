/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Fin
import MathlibExt.Combinatorics.SimpleGraph.BipartiteUniqueNeighbor
import Mathlib.Tactic

/-!
# Storing membership with one random bit probe

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10, pp. 126–127; The exercise asks for one-bit membership from a supplied
lossless expander with O(ε) error; the finite proof here gives 3ε for every ε>0, which is below
one half when ε<1/6. -/

public section

namespace CSLibExt.Coding.SingleProbeMembership

open Finset
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y] {d : ℕ}

/-- **Neighbourhood of a finite left set.** Each left vertex has the same $d$ labelled edges
into the right alphabet. The neighbourhood counts distinct endpoints, even if labels repeat.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126; The exercise counts distinct neighbors of a left set; here the
neighborhood is the image of all its labeled edges, ignoring repeated endpoints. -/
def nbr (f : X → Fin d → Y) (U : Finset X) : Finset Y := U.biUnion fun x ↦ univ.image (f x)

/-- **Number of probes into a given region.** For query $x$ count the labels whose endpoints
belong to $B$. This is a count with multiplicity; for $d>0$ division by $d$ gives its probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(2), p. 126; The exercise asks about outsiders hitting a neighborhood; here
the overlap count counts labels, including parallel edges. -/
def overlap (f : X → Fin d → Y) (x : X) (B : Finset Y) := (univ.filter fun j ↦ f x j ∈ B).card

/-- **One labelled bit probe.** On query $x$ and random label $j$, read only the Boolean
entry stored at $f(x,j)$. There is no second read or use of the stored set by the query rule.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(3), p. 126; The exercise asks for a one-bit query assuming the assignment
property; here the query reads the bit at one uniformly labeled neighbor. -/
def probe (f : X → Fin d → Y) (table : Y → Bool) (x : X) (j : Fin d) := table (f x j)

private abbrev err (f : X → Fin d → Y) (table : Y → Bool) (x : X) (v : Bool) :=
  (univ.filter fun j ↦ probe f table x j ≠ v).card
private abbrev expands (f : X → Fin d → Y) (K : ℕ) (ε : ℝ) :=
  ∀ U : Finset X, U.card ≤ K → (1-ε) * d * U.card ≤ (nbr f U).card

omit [DecidableEq X] in
private theorem edge (f : X → Fin d → Y) {U : Finset X} {x : X} (hx : x ∈ U) (j : Fin d) :
    f x j ∈ nbr f U := mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ (mem_univ _)⟩

omit [DecidableEq X] in
private theorem nbr_le (f : X → Fin d → Y) (U : Finset X) : (nbr f U).card ≤ U.card * d := by
  apply card_biUnion_le.trans (le_trans (b := ∑ _x ∈ U, d) ?_ (by simp))
  exact sum_le_sum fun x _ ↦ (card_image_le (f := f x)).trans_eq (by simp)

private theorem collision_budget (f : X → Fin d → Y) (S T : Finset X) :
    (nbr f (S ∪ T)).card + ∑ x ∈ T, overlap f x (nbr f S) ≤ (S.card + T.card) * d := by
  let B := nbr f S
  let fresh (x : X) := univ.filter fun j ↦ f x j ∉ B
  have sub : nbr f (S ∪ T) ⊆ B ∪ T.biUnion (fun x ↦ (fresh x).image (f x)) := by
    intro y hy; obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy; obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    by_cases h : f x j ∈ B
    · exact mem_union_left _ h
    · rcases mem_union.mp hx with hs | ht
      · exact (h (edge f hs j)).elim
      · exact mem_union_right _ (mem_biUnion.mpr ⟨x,ht,mem_image_of_mem _ (mem_filter.mpr
          ⟨mem_univ _,h⟩)⟩)
  have hsum := (card_le_card sub).trans (card_union_le ..)
  have hnew := card_biUnion_le (s := T) (t := fun x ↦ (fresh x).image (f x)) |>.trans
    (sum_le_sum fun _ _ ↦ card_image_le)
  have hsplit (x) : (fresh x).card + overlap f x B = d := by
    rw [add_comm]; simpa [fresh,overlap] using card_filter_add_card_filter_not (s := univ)
      (p := fun j ↦ f x j ∈ B)
  have hh := sum_congr (s₁ := T) rfl (fun x _ ↦ hsplit x)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at hh
  have hB : B.card ≤ S.card * d := nbr_le f S
  change _ + ∑ x ∈ T, overlap f x B ≤ _; rw [add_mul]; omega

/-- **Few outsiders have large overlap.** Suppose sets of $s\le K$ left vertices reach
at least $(1-\varepsilon)d$ distinct neighbours per vertex on average, with $d,\varepsilon>0$.
For $2|S|\le K$, at most $|S|/2$ outsiders have at least $3\varepsilon d$ labels leading to
$N(S)$. The conclusion uses integer cardinalities without rounding the overlap threshold.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(2), p. 126; The exercise asks for an O(ε)d overlap threshold; here 3εd
suffices to leave at most |S|/2 heavy outsiders when 2|S|≤K. -/
theorem heavy_outsiders [Fintype X] (f : X → Fin d → Y) {K : ℕ} {ε : ℝ} (hd : 0 < d) (he : 0 < ε)
    (h : ∀ U : Finset X, U.card ≤ K → (1-ε) * d * U.card ≤ (nbr f U).card)
    (S : Finset X) (hs : 2 * S.card ≤ K) :
    2 * (univ.filter fun x ↦ x ∉ S ∧ 3 * ε * d ≤ overlap f x (nbr f S)).card ≤ S.card := by
  let B := univ.filter fun x ↦ x ∉ S ∧ 3 * ε * d ≤ overlap f x (nbr f S)
  by_cases h0 : S = ∅
  · subst S; have hp : 0 < 3 * ε * d := by positivity
    simp [nbr,overlap,not_le.mpr hp]
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (s := B) (min_le_left B.card S.card)
  have hdis : Disjoint S T := disjoint_left.mpr fun x hx ht ↦ (mem_filter.mp (hT ht)).2.1 hx
  have hu := card_union_of_disjoint hdis
  have hN := h (S ∪ T) (by rw [hu,ht]; omega)
  have hc := collision_budget f S T
  have hr : ((nbr f (S ∪ T)).card : ℝ) + ∑ x ∈ T, (overlap f x (nbr f S) : ℝ) ≤
      (S.card + T.card : ℝ) * d := by exact_mod_cast hc
  have hsum := sum_le_sum (s := T) (fun x hx ↦ (mem_filter.mp (hT hx)).2.2)
  simp only [sum_const,nsmul_eq_mul] at hsum; rw [hu,Nat.cast_add] at hN
  have hmul : (ε * d) * (2 * T.card) ≤ (ε * d) * S.card := by nlinarith only [hN,hr,hsum]
  have hn : 2 * T.card ≤ S.card := by exact_mod_cast (le_of_mul_le_mul_left hmul (by positivity))
  have hspos : 0 < S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
  change 2 * B.card ≤ S.card; omega

private def degree (f : X → Fin d → Y) (U : Finset X) (y : Y) :=
  ∑ x ∈ U, (univ.filter fun j ↦ f x j = y).card
omit [DecidableEq X] in
private theorem deg_pos (f : X → Fin d → Y) {U : Finset X} {y : Y} (hy : y ∈ nbr f U) :
    0 < degree f U y := by
  obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy; obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  apply (card_pos.mpr (show (univ.filter fun i ↦ f x i = f x j).Nonempty from
    ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)).trans_le
  unfold degree; exact single_le_sum (f := fun z ↦ (univ.filter fun i ↦ f z i = f x j).card)
    (fun _ _ ↦ Nat.zero_le _) hx

omit [DecidableEq X] in
private theorem count_edges (f : X → Fin d → Y) (U : Finset X) (B : Finset Y) :
    ∑ y ∈ B, degree f U y = ∑ x ∈ U, overlap f x B := by
  unfold degree overlap; rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_card_fiberwise_eq_card_filter ..

omit [DecidableEq X] in
private theorem total (f : X → Fin d → Y) (U : Finset X) :
    ∑ y ∈ nbr f U, degree f U y = U.card * d := by
  rw [count_edges]; calc _ = ∑ _x ∈ U, d := sum_congr rfl fun x hx ↦ by
                            simp [overlap,edge f hx]
                         _ = _ := by simp

omit [DecidableEq X] in
/-- **Unique neighbours counted with edge multiplicity.** Fix a finite left set $U$ in a
degree-$d$ labelled bipartite graph. If its neighbourhood has size at least
$(1-\varepsilon)d|U|$, then at least $(1-2\varepsilon)d|U|$ right vertices receive exactly
one labelled edge from $U$. Two labels from the same vertex count as two edges, not one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126; The exercise asks for the (1−2ε)d|U| unique-neighbor count; here
it is proved counting all labeled edges, even repeated ones from one vertex. -/
theorem unique_count (f : X → Fin d → Y) (U : Finset X) {ε : ℝ}
    (h : (1 - ε) * d * U.card ≤ (nbr f U).card) :
    (1 - 2 * ε) * d * U.card ≤ ((nbr f U).filter fun y ↦
      (∑ x ∈ U, (univ.filter fun j ↦ f x j = y).card) = 1).card := by
  let N := nbr f U
  have hh := Finset.two_mul_card_filter_pos_le (s := N) (degree f U)
  rw [filter_true_of_mem fun y hy ↦ deg_pos f hy, total f U] at hh
  have hr : 2 * (N.card : ℝ) ≤ ((N.filter fun y ↦ degree f U y = 1).card : ℝ) + U.card * d := by
    exact_mod_cast hh
  change _ ≤ ((N.filter fun y ↦ degree f U y = 1).card : ℝ)
  change _ ≤ (N.card : ℝ) at h; nlinarith only [h,hr]

private theorem peel_vertex (f : X → Fin d → Y) {K : ℕ} {ε : ℝ} (h : expands f K ε)
    (U : Finset X) (hne : U.Nonempty) (hu : U.card ≤ K) :
    ∃ x ∈ U, (overlap f x (nbr f (U.erase x)) : ℝ) ≤ 2 * ε * d := by
  let N := nbr f U
  let B := N.filter fun y ↦ 2 ≤ degree f U y
  have tot : ∑ y ∈ N, degree f U y = U.card * d := total f U
  have elem (y) (hy : y ∈ N) : (if 2 ≤ degree f U y then degree f U y else 0) + 2 ≤
      2 * degree f U y := by have := deg_pos f hy; split <;> omega
  have budget := sum_le_sum elem
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, ← mul_sum, tot] at budget
  have hb (x) (hx : x ∈ U) : overlap f x (nbr f (U.erase x)) ≤ overlap f x B := by
    apply card_le_card; intro j hj; have hj' := (mem_filter.mp hj).2
    refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨edge f hx j,?_⟩⟩
    have h1 := deg_pos f hj'
    have h2 : 0 < (univ.filter fun i ↦ f x i = f x j).card := card_pos.mpr
      ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    unfold degree at *; rw [← sum_erase_add _ _ hx]; omega
  have hr : (∑ x ∈ U, (overlap f x B : ℝ)) + N.card * 2 ≤ 2 * (U.card * (d : ℝ)) := by
    exact_mod_cast (show ∑ x ∈ U, overlap f x B + N.card * 2 ≤ _ from
      (count_edges f U B) ▸ budget)
  by_contra! hh
  have hsum := sum_lt_sum_of_nonempty hne
    (fun x hx ↦ (hh x hx).trans_le (Nat.cast_le.mpr (hb x hx)))
  simp only [sum_const, nsmul_eq_mul] at hsum; have hn : (1-ε)*d*U.card ≤ N.card := h U hu
  nlinarith only [hsum,hn,hr]

omit [DecidableEq X] in
private theorem color (f : X → Fin d → Y) {K : ℕ} {ε : ℝ} (h : expands f K ε) (want : X → Bool)
    (U : Finset X) (hu : U.card ≤ K) : ∃ lab : Y → Bool, ∀ x ∈ U, (err f lab x (want x) : ℝ) ≤
      2 * ε * d := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with h0 | hne
    · subst U; exact ⟨fun _ ↦ false, by simp⟩
    obtain ⟨x,hx,hxlow⟩ := peel_vertex f h U hne hu
    let V := U.erase x
    obtain ⟨lab,hl⟩ := ih V (erase_ssubset hx) ((card_le_card (erase_subset ..)).trans hu)
    let lab' (y : Y) := if y ∈ nbr f V then lab y else want x
    refine ⟨lab',fun z hz ↦ ?_⟩
    by_cases heq : z = x
    · subst z; apply le_trans (b := (overlap f x (nbr f V) : ℝ)) _ hxlow
      apply Nat.cast_le.mpr; apply card_le_card; intro j hj
      by_contra hn; have hnot : f x j ∉ nbr f V := by simpa using hn
      exact (mem_filter.mp hj).2 (by simp [probe,lab',hnot])
    · have hz' : z ∈ V := mem_erase.mpr ⟨heq,hz⟩
      have eq : err f lab' z (want z) = err f lab z (want z) := by
        apply congrArg Finset.card; apply filter_congr; intro j _
        simp [probe,lab',edge f hz' j]
      rw [eq]; exact hl z hz'

/-- **One-bit membership representation for every small stored set.**
Let $X$ be a finite set of left vertices, $Y$ a set of right vertices, and $f$ give each left
vertex $d>0$ labelled edges into $Y$ (repeated endpoints allowed). Let $\varepsilon>0$ and $K$
be such that every set $U$ of at most $K$ left vertices has at least $(1-\varepsilon)d|U|$
distinct neighbours. Then for every set $S$ of left vertices with $2|S|\le K$ there is a Boolean
table indexed by right vertices such that, for every query $x$ (inside or outside $S$), at most
a $3\varepsilon$ fraction of the $d$ labels $j$ give a read $\mathrm{table}(f(x,j))$ different
from the membership bit of $x$ in $S$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(3)–(4), p. 126; The exercise asks for a layout with O(ε) probe error; here
one exists for 2|S|≤K, with error ≤3ε for every ε>0. -/
theorem exists_table [Finite X] (f : X → Fin d → Y) {K : ℕ} {ε : ℝ} (hd : 0 < d)
    (he : 0 < ε)
    (h : ∀ U : Finset X, U.card ≤ K → (1-ε) * d * U.card ≤ (nbr f U).card)
    (S : Finset X) (hs : 2 * S.card ≤ K) :
    ∃ table : Y → Bool, ∀ x, ((univ.filter fun j ↦ probe f table x j ≠ decide (x ∈ S)).card : ℝ) /
      d ≤ 3 * ε := by
  let _ := Fintype.ofFinite X
  let B : Finset X := univ.filter fun x ↦ x ∉ S ∧ 3 * ε * d ≤ overlap f x (nbr f S)
  have hb : 2 * B.card ≤ S.card := heavy_outsiders f hd he h S hs
  have hu : (S ∪ B).card ≤ K := (card_union_le ..).trans (by omega)
  obtain ⟨lab,hl⟩ := color f h (fun x ↦ decide (x ∈ S)) (S ∪ B) hu
  let table (y : Y) := if y ∈ nbr f S then lab y else false
  refine ⟨table, fun x ↦ (div_le_iff₀ (Nat.cast_pos.mpr hd)).mpr ?_⟩
  have h23 : 2 * ε * d ≤ 3 * ε * d := by nlinarith [mul_nonneg he.le (Nat.cast_nonneg d)]
  change (err f table x (decide (x ∈ S)) : ℝ) ≤ 3 * ε * d
  by_cases hx : x ∈ S
  · have hh : err f table x true = err f lab x true := by simp [err,probe,table,edge f hx]
    rw [decide_eq_true hx,hh]; simpa only [decide_eq_true hx] using
      (hl x (mem_union_left B hx)).trans h23
  · by_cases hB : x ∈ B
    · have hle : err f table x false ≤ err f lab x false := by
        apply card_le_card; intro j hj
        have hbad := (mem_filter.mp hj).2
        by_cases hm : f x j ∈ nbr f S
        · exact mem_filter.mpr ⟨mem_univ _, by simpa only [probe,table,ite_eq_left hm] using hbad⟩
        · exact (hbad (by simp [probe,table,hm])).elim
      rw [decide_eq_false hx]; apply (Nat.cast_le.mpr hle).trans
      simpa only [decide_eq_false hx] using (hl x (mem_union_right S hB)).trans h23
    · have hsmall : (overlap f x (nbr f S) : ℝ) < 3 * ε * d := by simpa [B,hx] using hB
      apply le_trans _ hsmall.le; apply Nat.cast_le.mpr; apply card_le_card; intro j hj
      by_contra hn; have hnot : f x j ∉ nbr f S := by simpa using hn
      exact (mem_filter.mp hj).2 (by simp [probe, table, hnot, hx])

/-- **One-bit membership with error below one half.** Under the hypotheses of `exists_table`
(a finite left set $X$, degree $d>0$, and at least $(1-\varepsilon)d|U|$ distinct neighbours for
every set $U$ of at most $K$ left vertices), assume moreover $0<\varepsilon<1/6$. Then for every
set $S$ with $2|S|\le K$ there is a Boolean table on the right vertices such that, for every
query $x$, fewer than half of the $d$ labels $j$ give a read $\mathrm{table}(f(x,j))$ different
from the membership bit of $x$ in $S$. -/
theorem exists_table_lt_half [Finite X] (f : X → Fin d → Y) {K : ℕ} {ε : ℝ} (hd : 0 < d)
    (he : 0 < ε) (hsmall : ε < 1 / 6)
    (h : ∀ U : Finset X, U.card ≤ K → (1-ε) * d * U.card ≤ (nbr f U).card)
    (S : Finset X) (hs : 2 * S.card ≤ K) :
    ∃ table : Y → Bool, ∀ x, ((univ.filter fun j ↦ probe f table x j ≠ decide (x ∈ S)).card : ℝ) /
      d < 1 / 2 := by
  obtain ⟨table, ht⟩ := exists_table f hd he h S hs
  exact ⟨table, fun x ↦ (ht x).trans_lt (by linarith)⟩

end CSLibExt.Coding.SingleProbeMembership
