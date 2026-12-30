/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Ring

/-!
# Block-count homomesy for toggling noncrossing partitions (AIM dynamical combinatorics, Conj. 5.8)

AIM workshop Dynamical algebraic combinatorics, pre-workshop document, §5.4, Conjecture 5.8: for a
noncrossing partition of `{1, …, n}` and `i < j`, the toggle `τ_{i,j}` splits a block at consecutive
elements `i, j`, merges a block ending at `i` with one starting at `j` when the result is
noncrossing, and otherwise does nothing; `σ` toggles successively at `(1,2), (2,3), …, (n-1,n),
(1,3), …, (n-2,n), …, (1,n)`. The number of blocks is homomesic under `σ` with average `(n + 1)/2`
on each orbit.

The main result is `noncrossingToggleBlockHomomesy_holds`, which proves the claim
`noncrossingToggleBlockHomomesy` about the toggle composite on arc sets.

Source: AIM workshop Dynamical algebraic combinatorics, pre-workshop document,
http://aimath.org/pastworkshops/dac_preworkshop.pdf, §5.4, Conjecture 5.8. UnsolvedMath record
UM-20003229 (`AIM-OTHER-0036`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

A noncrossing partition is its linear representation (Einstein et al., §1): the arcs `(i, j)`, `i <
j`, joining successive elements of a block, with no two arcs crossing or sharing a left or a right
endpoint; it has `n - #arcs` blocks. The toggle at `(i, j)` removes the arc if present and otherwise
adds it when the result is again such a representation, which is the list's split/merge rule.
Homomesy is stated through periods: whenever `σ^L P = P`, `L ≥ 1`, the block counts of `P, …,
σ^{L-1} P` sum to `L (n + 1)/2`. `n ≥ 1`: for `n = 0` the empty partition has `0` blocks. A
computation of `σ` for `n ≤ 8` reproduces the orbit sizes the document lists (`14 = 14`, `42 = 15 +
13 + 5 + 3 + 3 + 3`, …, `1430 = 1240 + 144 + 32 + 8 + 6`). The UnsolvedMath record restates `σ` as
Kreweras complementation; the document's `σ` is the toggle composite above, and the statement
follows the document. MathlibExt's `NoncrossingPartition` (finpartitions of `Fin n`) is not used
because the toggles act on arcs; the linear representations are in bijection with `NC(n)` (Einstein
et al., §1).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.NoncrossingToggleBlockHomomesyAIMOtherProblem36Wanted

/-- **Arc sets.** For a natural number $n$, an arc set on $n$ points is a finite set of ordered
pairs $(i, j)$, called arcs, with $i, j \in \{0, 1, \dots, n - 1\}$. -/
abbrev ArcSet (n : ℕ) := Finset (Fin n × Fin n)

/-- **Noncrossing arc sets.** An arc set $P$ on $n$ points is noncrossing when every arc
$(i, j) \in P$ has $i < j$ and any two distinct arcs $(i, j)$ and $(k, l)$ of $P$ satisfy
$i \ne k$, $j \ne l$, and not $i < k < j < l$. So distinct arcs do not cross and share
neither a left nor a right endpoint.

These arc sets are the linear representations of the noncrossing partitions of
$\{0, 1, \dots, n - 1\}$, in which the arcs join consecutive elements of each block. -/
def IsNoncrossingArcSet {n : ℕ} (P : ArcSet n) : Prop :=
  (∀ a ∈ P, a.1 < a.2) ∧
    ∀ a ∈ P, ∀ b ∈ P, a ≠ b → ¬ (a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2) ∧ a.1 ≠ b.1 ∧ a.2 ≠ b.2

open Classical in
/-- **Toggle at an arc.** For an arc $a = (i, j)$ and an arc set $P$ on $n$ points, the toggle
$\tau_{i,j}$ sends $P$ to $P \setminus \{a\}$ if $a \in P$; otherwise to $P \cup \{a\}$ if
$P \cup \{a\}$ is a noncrossing arc set; and otherwise it leaves $P$ unchanged. -/
noncomputable def toggle {n : ℕ} (a : Fin n × Fin n) (P : ArcSet n) : ArcSet n :=
  if a ∈ P then P.erase a else if IsNoncrossingArcSet (insert a P) then insert a P else P

/-- **Toggle order.** For a natural number $n$, the toggle order on $n$ points is the list of all
arcs $(i, i + d)$ with $d \ge 1$, $i \ge 0$ and $i + d \le n - 1$, ordered by length
$d = 1, \dots, n - 1$ and, for each length, by increasing left endpoint $i$. In $1$-indexed form it
is $(1,2), (2,3), \dots, (n-1,n), (1,3), \dots, (n-2,n), \dots, (1,n)$. -/
def toggleOrder (n : ℕ) : List (Fin n × Fin n) :=
  (List.range n).tail.flatMap fun d =>
    (List.finRange n).filterMap fun i =>
      if h : i.val + d < n then some (i, ⟨i.val + d, h⟩) else none

/-- **Toggle composite.** The toggle composite $\sigma$ on $n$ points sends an arc set $P$ on $n$
points to the arc set obtained from $P$ by applying the toggles $\tau_{i,j}$ at the arcs
$(i, j)$ of the toggle order on $n$ points one after another, in the order of that list. -/
noncomputable def toggleComposite (n : ℕ) (P : ArcSet n) : ArcSet n :=
  (toggleOrder n).foldl (fun Q a => toggle a Q) P

/-- **Block count.** The block count of an arc set $P$ on $n$ points is $n - |P|$, where the
subtraction is truncated at $0$.

When $P$ is a noncrossing arc set, this is the number of blocks of the noncrossing partition whose
linear representation is $P$. -/
def blockCount {n : ℕ} (P : ArcSet n) : ℕ :=
  n - P.card

/-- **Block-count homomesy claim for toggling noncrossing partitions.** Let $\sigma_n$ be the
toggle composite on $n$ points and $\sigma_n^k$ its $k$-fold iterate. The claim states that for
every $n \ge 1$, every noncrossing arc set $P$ on $n$ points and every $L \ge 1$ with
$\sigma_n^L(P) = P$, twice the sum of the block counts of
$P, \sigma_n(P), \dots, \sigma_n^{L-1}(P)$ equals $L(n + 1)$. That is, the number of blocks is
homomesic under $\sigma_n$ with average $(n + 1)/2$.

Source: AIM workshop Dynamical algebraic combinatorics, pre-workshop document, §5.4,
Conjecture 5.8. -/
def noncrossingToggleBlockHomomesy : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ P : ArcSet n, IsNoncrossingArcSet P → ∀ L : ℕ, 1 ≤ L →
    (toggleComposite n)^[L] P = P →
      2 * ∑ k ∈ Finset.range L, blockCount ((toggleComposite n)^[k] P) = L * (n + 1)

/-- For a noncrossing arc set `P`, toggling at a length-one arc `p` leaves `p` present exactly
when no arc of `P` has the same left endpoint as `p` or the same right endpoint as `p`. -/
private theorem mem_toggle_shortArc {n : ℕ} {P : ArcSet n} (hP : IsNoncrossingArcSet P)
    {p : Fin n × Fin n} (hp : p.2.val = p.1.val + 1) :
    p ∈ toggle p P ↔ ∀ a ∈ P, a.1 ≠ p.1 ∧ a.2 ≠ p.2 := by
  have htoggle : p ∈ toggle p P ↔ p ∉ P ∧ IsNoncrossingArcSet (insert p P) := by
    unfold toggle
    split_ifs <;> simp_all
  rw [htoggle]
  refine ⟨fun ⟨hpP, h⟩ a ha => (h.2 a (Finset.mem_insert_of_mem ha) p
    (Finset.mem_insert_self p P) (ne_of_mem_of_not_mem ha hpP)).2,
    fun h => ⟨fun hpP => (h p hpP).1 rfl, ?_⟩⟩
  simp only [IsNoncrossingArcSet, Finset.forall_mem_insert]
  refine ⟨⟨by omega, hP.1⟩, ⟨fun hne => absurd rfl hne, fun a ha _ => ?_⟩,
    fun a ha => ⟨fun _ => ?_, hP.2 a ha⟩⟩
  all_goals
    have h1 := h a ha
    have h2 := hP.1 a ha
    omega

/-- Let `p` be a length-one arc. Two arcs of a noncrossing arc set that each have the same left
endpoint as `p` or the same right endpoint as `p` are equal. -/
private theorem eq_of_meets_shortArc {n : ℕ} {P : ArcSet n} (hP : IsNoncrossingArcSet P)
    {p a b : Fin n × Fin n} (hp : p.2.val = p.1.val + 1) (ha : a ∈ P) (hb : b ∈ P)
    (hap : a.1 = p.1 ∨ a.2 = p.2) (hbp : b.1 = p.1 ∨ b.2 = p.2) : a = b := by
  by_contra hne
  have h1 := hP.1 a ha
  have h2 := hP.1 b hb
  have h3 := hP.2 a ha b hb hne
  have h4 := hP.2 b hb a ha (Ne.symm hne)
  omega

/-- Toggling at `b` does not change whether a different arc `a` is present. -/
private theorem mem_toggle_of_ne {n : ℕ} {a b : Fin n × Fin n} (hab : a ≠ b) {P : ArcSet n} :
    a ∈ toggle b P ↔ a ∈ P := by
  unfold toggle
  split_ifs <;> simp [hab]

/-- Toggling at the arcs of a list that does not contain `a` does not change whether `a` is
present. -/
private theorem mem_foldl_toggle {n : ℕ} {l : List (Fin n × Fin n)} {a : Fin n × Fin n}
    (ha : a ∉ l) (P : ArcSet n) : a ∈ l.foldl (fun Q c => toggle c Q) P ↔ a ∈ P :=
  List.foldlRecOn (motive := fun Q => a ∈ Q ↔ a ∈ P) l _ Iff.rfl fun _ h _ hc =>
    (mem_toggle_of_ne (ne_of_mem_of_not_mem hc ha).symm).trans h

/-- Toggling at the arcs of a list turns a noncrossing arc set into a noncrossing arc set. -/
private theorem foldl_toggle_noncrossing {n : ℕ} (l : List (Fin n × Fin n)) {P : ArcSet n}
    (hP : IsNoncrossingArcSet P) :
    IsNoncrossingArcSet (l.foldl (fun Q c => toggle c Q) P) := by
  refine List.foldlRecOn (motive := IsNoncrossingArcSet) l _ hP fun Q hQ c _ => ?_
  unfold toggle
  split_ifs with _ h
  · exact ⟨fun a ha => hQ.1 a (Finset.mem_of_mem_erase ha), fun a ha b hb =>
      hQ.2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)⟩
  exacts [h, hQ]

/-- Every iterate of the toggle composite sends a noncrossing arc set to a noncrossing arc set. -/
private theorem iterate_toggleComposite_noncrossing {n : ℕ} {P : ArcSet n}
    (hP : IsNoncrossingArcSet P) (t : ℕ) : IsNoncrossingArcSet ((toggleComposite n)^[t] P) :=
  Function.Iterate.rec IsNoncrossingArcSet hP (fun _ => foldl_toggle_noncrossing _) t

/-- An arc `(i, j)` is in the toggle order exactly when `i < j`. -/
private theorem mem_toggleOrder {n : ℕ} {a : Fin n × Fin n} :
    a ∈ toggleOrder n ↔ a.1 < a.2 := by
  simp only [toggleOrder, List.tail_range, List.mem_flatMap, List.mem_range'_1, List.mem_filterMap,
    List.mem_finRange, true_and]
  constructor
  · rintro ⟨d, hd, i, hi⟩
    split_ifs at hi
    obtain rfl := Option.some.inj hi
    exact Fin.lt_def.2 (by dsimp only; omega)
  · intro h
    refine ⟨a.2.val - a.1.val, by omega, a.1, ?_⟩
    rw [dite_eq_left (by omega)]
    exact congrArg some (Prod.ext rfl (Fin.ext (by dsimp only; omega)))

/-- The toggle order lists shorter arcs before longer ones, and arcs of equal length by strictly
increasing left endpoint. -/
private theorem toggleOrder_pairwise (n : ℕ) : (toggleOrder n).Pairwise fun a b =>
    a.2.val - a.1.val < b.2.val - b.1.val ∨
      a.2.val - a.1.val = b.2.val - b.1.val ∧ a.1 < b.1 := by
  simp only [toggleOrder, List.tail_range, List.pairwise_flatMap, List.pairwise_filterMap,
    List.mem_filterMap]
  refine ⟨fun d _ => (List.pairwise_lt_finRange n).imp fun hij a ha b hb => ?_,
    (List.pairwise_lt_range' 1).imp fun hde a ⟨i, _, ha⟩ b ⟨j, _, hb⟩ => ?_⟩
  all_goals
    split_ifs at ha hb
    obtain rfl := Option.some.inj ha
    obtain rfl := Option.some.inj hb
    dsimp only
    omega

/-- For a noncrossing arc set `P`, a length-one arc `p` is present after the toggle composite is
applied to `P` exactly when no arc of `P` has the same left endpoint as `p` or the same right
endpoint as `p`. -/
private theorem mem_toggleComposite_iff {n : ℕ} {P : ArcSet n} (hP : IsNoncrossingArcSet P)
    {p : Fin n × Fin n} (hp : p.2.val = p.1.val + 1) :
    p ∈ toggleComposite n P ↔ ∀ a ∈ P, a.1 ≠ p.1 ∧ a.2 ≠ p.2 := by
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (mem_toggleOrder.2 (show p.1 < p.2 by omega))
  have hpw := toggleOrder_pairwise n
  rw [hl, List.pairwise_append, List.pairwise_cons] at hpw
  have hp₂ : p ∉ l₂ := fun h => by have := hpw.2.1.1 p h; omega
  rw [toggleComposite, hl, List.foldl_append, List.foldl_cons, mem_foldl_toggle hp₂,
    mem_toggle_shortArc (foldl_toggle_noncrossing l₁ hP) hp]
  refine forall_congr' fun a => ?_
  by_cases ha : a ∈ l₁
  · have h1 := hpw.2.2 a ha p (by simp)
    have h2 : a.1 < a.2 := mem_toggleOrder.1 (hl ▸ List.mem_append_left _ ha)
    exact iff_of_true (fun _ => by omega) (fun _ => by omega)
  · rw [mem_foldl_toggle ha]

/-- The endpoint count of `P` at `p`: the number of arcs of `P` whose left endpoint is that of `p`
plus the number of arcs of `P` whose right endpoint is that of `p`. -/
private def endpointCount {n : ℕ} (p : Fin n × Fin n) (P : ArcSet n) : ℕ :=
  ∑ a ∈ P, ((if a.1 = p.1 then 1 else 0) + if a.2 = p.2 then 1 else 0)

/-- For a noncrossing arc set `P` and a length-one arc `p`, the endpoint count of `P` at `p`, plus
`1` if `p` is present after the toggle composite is applied to `P`, equals `1`, plus `1` if `p`
is in `P`. -/
private theorem endpointCount_add {n : ℕ} {P : ArcSet n} (hP : IsNoncrossingArcSet P)
    {p : Fin n × Fin n} (hp : p.2.val = p.1.val + 1) :
    endpointCount p P + (if p ∈ toggleComposite n P then 1 else 0) =
      1 + if p ∈ P then 1 else 0 := by
  simp only [mem_toggleComposite_iff hP hp, endpointCount]
  by_cases h : ∀ a ∈ P, a.1 ≠ p.1 ∧ a.2 ≠ p.2
  · rw [Finset.sum_eq_zero fun a ha => by simp [h a ha], ite_eq_left h,
      ite_eq_right fun hpP => (h p hpP).1 rfl]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨a, ha, hap⟩ := h
    replace hap : a.1 = p.1 ∨ a.2 = p.2 := by tauto
    have hpa : p ∈ P ↔ a.1 = p.1 ∧ a.2 = p.2 :=
      ⟨fun hpP => by simp [eq_of_meets_shortArc hP hp ha hpP hap (.inl rfl)],
        fun h => Prod.ext h.1 h.2 ▸ ha⟩
    rw [Finset.sum_eq_single_of_mem a ha fun b hb hne => ?_]
    · simp only [hpa]
      split_ifs <;> simp_all
    · have := mt (eq_of_meets_shortArc hP hp hb ha · hap) hne
      simp_all

/-- Let `σ` be the toggle composite and `P` a noncrossing arc set with `σ^L(P) = P`. Then the
endpoint counts of `P, σ(P), …, σ^(L-1)(P)` at a length-one arc `p` sum to `L`. -/
private theorem sum_endpointCount {n : ℕ} {P : ArcSet n} (hP : IsNoncrossingArcSet P) {L : ℕ}
    (hL : (toggleComposite n)^[L] P = P) {p : Fin n × Fin n} (hp : p.2.val = p.1.val + 1) :
    ∑ t ∈ Finset.range L, endpointCount p ((toggleComposite n)^[t] P) = L := by
  have h : ∀ m, ∑ t ∈ Finset.range m, endpointCount p ((toggleComposite n)^[t] P) +
      (if p ∈ (toggleComposite n)^[m] P then 1 else 0) = m + if p ∈ P then 1 else 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have := endpointCount_add (iterate_toggleComposite_noncrossing hP m) hp
      rw [Finset.sum_range_succ, Function.iterate_succ_apply']
      omega
  simpa [hL] using h L

/--
**Block-count homomesy for toggling noncrossing partitions.** The block-count homomesy claim
holds: with $\sigma_n$ the toggle composite on $n$ points and $\sigma_n^k$ its $k$-fold iterate,
for every $n \ge 1$, every noncrossing arc set $P$ on $n$ points and every $L \ge 1$ with
$\sigma_n^L(P) = P$, twice the sum of the block counts of
$P, \sigma_n(P), \dots, \sigma_n^{L-1}(P)$ equals $L(n + 1)$.

Source: AIM workshop Dynamical algebraic combinatorics, pre-workshop document,
http://aimath.org/pastworkshops/dac_preworkshop.pdf, §5.4, Conjecture 5.8; resolution: D. Einstein,
M. Farber, E. Gunawan, M. Joseph, M. Macauley, J. Propp and S. Rubinstein-Salzedo, Noncrossing
partitions, toggles, and homomesies, Electron. J. Combin. 23 (2016), no. 3, Paper 3.52,
arXiv:1510.06362, Theorem 4.5 and Corollary 4.7: for every partial Coxeter element w of the toggle
group (each toggle τ_{i,j} at most once) containing every τ_{i,i+1}, in particular every Coxeter
element, the block count β is (n + 1)/2-mesic on NC(n); σ toggles every arc exactly once,
https://doi.org/10.37236/5648.
-/
theorem noncrossingToggleBlockHomomesy_holds : noncrossingToggleBlockHomomesy := by
  intro n hn P hP L hL hper
  have hnc := iterate_toggleComposite_noncrossing hP
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hcard : ∑ t ∈ Finset.range L, 2 * ((toggleComposite (m + 1))^[t] P).card = m * L := by
    calc
      _ = ∑ t ∈ Finset.range L, ∑ k ∈ Finset.range m, ∑ a ∈ (toggleComposite (m + 1))^[t] P,
          ((if a.1.val = k then 1 else 0) + if a.2.val = k + 1 then 1 else 0) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_comm, Finset.sum_const_nat fun a ha => ?_, mul_comm]
        have ha' := (hnc t).1 a ha
        obtain ⟨j, hj⟩ : ∃ j, a.2.val = j + 1 := ⟨a.2.val - 1, by omega⟩
        simp [Finset.sum_add_distrib, hj, show a.1.val < m by omega, show j < m by omega]
      _ = ∑ k ∈ Finset.range m, L := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.1 hk
        simpa [endpointCount, Fin.ext_iff] using sum_endpointCount hP hper
          (p := (⟨k, by omega⟩, ⟨k + 1, by omega⟩)) rfl
      _ = m * L := by simp
  have hblock : ∑ t ∈ Finset.range L, (2 * blockCount ((toggleComposite (m + 1))^[t] P) +
      2 * ((toggleComposite (m + 1))^[t] P).card) = L * (2 * (m + 1)) := by
    rw [Finset.sum_const_nat (m := 2 * (m + 1)) fun t _ => ?_, Finset.card_range]
    have h := Finset.card_le_card_of_injOn (t := Finset.univ) Prod.fst (by simp)
      fun a ha b hb hab => by_contra fun hne => ((hnc t).2 a ha b hb hne).2.1 hab
    rw [Finset.card_univ, Fintype.card_fin] at h
    simp only [blockCount]
    omega
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcard] at hblock
  exact Nat.add_right_cancel (hblock.trans (by ring))

end MathlibExt.Combinatorics.NoncrossingToggleBlockHomomesyAIMOtherProblem36Wanted
