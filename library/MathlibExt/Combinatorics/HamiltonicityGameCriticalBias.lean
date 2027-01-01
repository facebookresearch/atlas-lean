/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Critical bias of the Hamiltonicity Maker-Breaker game (Oberwolfach Report 1/2008)

T. Szabó (joint with H. Gebauer and M. Krivelevich), Thresholds for positional games, Oberwolfach
Report 1/2008, pp. 56-59. Open Problem 2: "Can Maker build a Hamilton cycle while playing against a
Breaker of bias `(1 - o(1)) n / ln n`?" Further open problem 1: "Close the remaining gap in Open
Problem 2." The report recalls the upper bound `(1 + ε) n / ln n` of Chvátal and Erdős for the
connectivity game and notes that the Hamiltonicity game is harder for Maker to win.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Tactic
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
Source: T. Szabó (joint with H. Gebauer and M. Krivelevich), Thresholds for positional games, in
Combinatorics, Oberwolfach Reports 5 (2008), no. 1, pp. 56-59, DOI 10.4171/OWR/2008/01. UnsolvedMath
record UM-30000900 (`OWR-1782-013`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The `(1 : b)` Maker-Breaker game on the edges of `Kₙ` with Breaker moving first, the convention of
both resolving sources (Krivelevich, Section 1; Chvátal-Erdős, Section 1): Breaker claims `b` free
edges per turn (all remaining ones if fewer are left), Maker one, and Maker wins if his graph
contains a Hamilton cycle when the board is exhausted. `MakerCanForce` is the backward-induction
semantics of the OpenConjectures entry `EqualitiesAmongCriticalBiasesInPositionalGames`, copied
because WantedExt cannot import OpenConjectures (MathlibExt's `SetFamily.MakerBreaker` covers only
unbiased games); `MakerWinsBreakerFirst` quantifies over Breaker's first move. 'Closing the gap' is
the critical bias `(1 + o(1)) n / ln n`, stated without the bias-monotonicity lemma: for every `ε >
0` and all large `n` Maker wins for every bias `0 < b ≤ (1 - ε) n / ln n` (both sources take `b` a
positive integer) and loses for every `b ≥ (1 + ε) n / ln n`.
-/

namespace MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

open Filter

/-- **Edges of the complete graph $K_n$.** For a natural number $n$, the complete board is the
finite set of edges of the complete graph $K_n$ on the vertex set $\{0, 1, \dots, n - 1\}$, that is,
the set of all unordered pairs $\{i, j\}$ of distinct vertices $i \ne j$. -/
@[expose] public def completeBoard (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeFinset

/-- **Free elements of a position.** For finite sets $X$ (the board), $M$ (the elements claimed
by Maker) and $R$ (the elements claimed by Breaker), the free elements are the elements of $X$
claimed by neither player, that is, the set $X \setminus (M \cup R)$. -/
@[expose] public def freeElems {α : Type*} [DecidableEq α]
    (board maker breaker : Finset α) : Finset α :=
  board \ (maker ∪ breaker)

/-- **Maker can force a win in the biased Maker-Breaker game.** Fix a finite board $X$, a bias
$b \in \mathbb{N}$ and a property of finite sets, Maker's target. At a position $(M, R)$, where
$M$ and $R$ are the sets claimed so far by Maker and by Breaker, an element of $X$ is free if it
lies in neither $M$ nor $R$. The relation "Maker, to move at $(M, R)$, can force a win" is the
least one satisfying two rules: it holds when no element of $X$ is free and $M$ satisfies the
target; and it holds when there is a free element $e$ such that, for every set $R'$ of exactly
$\min(b, r)$ of the $r$ elements that are free after $e$ is claimed, Maker can force a win at
$(M \cup \{e\}, R \cup R')$. Thus Maker claims one free element per turn, Breaker answers with
$b$ of them (all remaining ones if fewer are free), play ends when the board is exhausted, and
Maker wins if his set satisfies the target. -/
public inductive MakerCanForce {α : Type*} [DecidableEq α] (board : Finset α) (b : ℕ)
    (target : Finset α → Prop) : Finset α → Finset α → Prop where
  | terminal (maker breaker : Finset α) (exhausted : freeElems board maker breaker = ∅)
      (won : target maker) : MakerCanForce board b target maker breaker
  | move (maker breaker : Finset α) (e : α) (free : e ∈ freeElems board maker breaker)
      (againstEveryResponse : ∀ response : Finset α,
        response ⊆ (freeElems board maker breaker).erase e →
        response.card = min b ((freeElems board maker breaker).erase e).card →
        MakerCanForce board b target (insert e maker) (breaker ∪ response)) :
      MakerCanForce board b target maker breaker

/-- **Maker wins the biased game with Breaker moving first.** For a finite board $X$, a bias
$b \in \mathbb{N}$ and a target property of Maker's claimed set, Maker wins the $(1 : b)$
Maker-Breaker game on $X$ in which Breaker moves first when, for every set $F \subseteq X$ of
exactly $\min(b, |X|)$ elements that Breaker may claim in his first move, Maker can force a win
when it is his turn at the position where he has claimed nothing and Breaker has claimed $F$.

Breaker moving first is the convention of both sources (Krivelevich, Section 1: "We assume that
Breaker moves first"; Chvátal-Erdős, Section 1: "with the Breaker going first"). -/
@[expose] public def MakerWinsBreakerFirst {α : Type*} [DecidableEq α] (board : Finset α) (b : ℕ)
    (target : Finset α → Prop) : Prop :=
  ∀ first : Finset α, first ⊆ board → first.card = min b board.card →
    MakerCanForce board b target ∅ first

/-- **Maker's Hamiltonicity target.** For a natural number $n$, a set $C$ of unordered pairs of
vertices from $\{0, 1, \dots, n - 1\}$ meets the Hamiltonicity target when the simple graph on
these $n$ vertices whose edges are the pairs of distinct vertices in $C$ is Hamiltonian: it has a
cycle passing through every vertex exactly once, with the convention that the one-vertex graph is
Hamiltonian. -/
@[expose] public def HamiltonianTarget (n : ℕ) (claimed : Finset (Sym2 (Fin n))) : Prop :=
  (SimpleGraph.fromEdgeSet (claimed : Set (Sym2 (Fin n)))).IsHamiltonian

/-- **The Hamiltonicity critical-bias property.** This is the statement that the critical bias of
the Hamiltonicity game is $(1 + o(1))\, n / \ln n$. In the $(1 : b)$ Maker-Breaker game on the
edges of the complete graph $K_n$ with Breaker moving first, Breaker claims $b$ free edges per
turn (all remaining free edges if fewer than $b$ are left), Maker claims one free edge per turn,
and Maker wins if, once every edge is claimed, his edges contain a Hamilton cycle. The property
says that for every real $\varepsilon > 0$ there is $n_0$ such that for every $n \ge n_0$, Maker
has a winning strategy for every natural number $b$ with $0 < b \le (1 - \varepsilon)\, n / \ln n$,
and Maker has no winning strategy for any natural number $b \ge (1 + \varepsilon)\, n / \ln n$. -/
@[expose] public def hamiltonicityCriticalBias : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (∀ b : ℕ, 0 < b → (b : ℝ) ≤ (1 - ε) * n / Real.log n →
      MakerWinsBreakerFirst (completeBoard n) b (HamiltonianTarget n)) ∧
    (∀ b : ℕ, (1 + ε) * n / Real.log n ≤ b →
      ¬ MakerWinsBreakerFirst (completeBoard n) b (HamiltonianTarget n))

private theorem free_after_pick {α : Type*} [DecidableEq α]
    (X M R : Finset α) (e : α) :
    freeElems X (insert e M) R = (freeElems X M R).erase e := by
  ext a
  simp only [freeElems, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
    Finset.mem_erase]
  tauto

private theorem early_win {α : Type*} [DecidableEq α] (X : Finset α) (b : ℕ)
    {T : Finset α → Prop} (hmono : Monotone T) (M R : Finset α) (hM : T M) :
    MakerCanForce X b T M R := by
  classical
  by_cases h : (freeElems X M R).Nonempty
  · obtain ⟨e, he⟩ := h
    refine .move M R e he fun A _ _ => ?_
    have hsmall : freeElems X (insert e M) (R ∪ A) ⊆ (freeElems X M R).erase e := by
      rw [← free_after_pick]
      intro x hx
      simp only [freeElems, Finset.mem_sdiff, Finset.mem_union] at hx ⊢
      tauto
    have hlt := (Finset.card_le_card hsmall).trans_lt (Finset.card_erase_lt_of_mem he)
    exact early_win X b hmono _ _ (hmono (Finset.subset_insert e M) hM)
  · exact .terminal M R (Finset.not_nonempty_iff_eq_empty.mp h) hM
termination_by (freeElems X M R).card

private theorem pad_claim {α : Type*} {free required : Finset α} {b : ℕ}
    (hs : required ⊆ free) (hc : required.card ≤ b) :
    ∃ A : Finset α, required ⊆ A ∧ A ⊆ free ∧ A.card = min b free.card := by
  classical
  exact Finset.exists_subsuperset_card_eq hs (le_min hc (Finset.card_le_card hs))
    (min_le_right _ _)

private def breakerToMove {α : Type*} [DecidableEq α] (X : Finset α) (b : ℕ)
    (T : Finset α → Prop) (M R : Finset α) : Prop :=
  ∃ A ⊆ freeElems X M R, A.card = min b (freeElems X M R).card ∧
    ¬ MakerCanForce X b T M (R ∪ A)

private theorem refute_move {α : Type*} [DecidableEq α] {X M R : Finset α} {b : ℕ}
    {T : Finset α → Prop} (h : ¬ T M)
    (next : ∀ e ∈ freeElems X M R, breakerToMove X b T (insert e M) R) :
    ¬ MakerCanForce X b T M R := by
  intro win
  cases win with
  | terminal _ _ _ won => exact h won
  | move _ _ e he against =>
    obtain ⟨A, hA, hc, lose⟩ := next e he
    rw [free_after_pick] at hA hc
    exact lose (against A hA hc)

private theorem not_force_blocked {α : Type*} [DecidableEq α] {X M R S : Finset α}
    {b : ℕ} {T : Finset α → Prop} (hit : ∀ C, T C → ¬ Disjoint C S)
    (hM : Disjoint M S) (hR : S ⊆ R) : ¬ MakerCanForce X b T M R := by
  intro win
  induction win with
  | terminal m r _ won => exact hit m won hM
  | move m r e he _ ih =>
    obtain ⟨A, _, hA, hc⟩ := pad_claim (b := b)
      (Finset.empty_subset ((freeElems X m r).erase e)) (by simp)
    apply ih A hA hc _ (fun _ hx => Finset.mem_union_left _ (hR hx))
    rw [Finset.disjoint_left] at hM ⊢
    intro x hx hs
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (Finset.mem_sdiff.mp he).2 (Finset.mem_union_right _ (hR hs))
    · exact hM hx hs

private theorem hamiltonianTarget_mono (n : ℕ) : Monotone (HamiltonianTarget n) := by
  intro A B hAB
  change (SimpleGraph.fromEdgeSet (A : Set (Sym2 (Fin n)))).IsHamiltonian →
    (SimpleGraph.fromEdgeSet (B : Set (Sym2 (Fin n)))).IsHamiltonian
  have hle : SimpleGraph.fromEdgeSet (A : Set (Sym2 (Fin n))) ≤
      SimpleGraph.fromEdgeSet (B : Set (Sym2 (Fin n))) := by
    intro x y h
    exact ⟨hAB h.1, h.2⟩
  intro h
  exact h.mono hle

-- For pairwise independent boxes, spread the bias evenly across the surviving boxes.
private def boxQuota (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => boxQuota b k + b / (k + 1)

private theorem box_strategy {α ι : Type*} [DecidableEq α]
    {X : Finset α} {b : ℕ} {T : Finset α → Prop} (S : ι → Finset α)
    (onBoard : ∀ i, S i ⊆ X) (hit : ∀ i C, T C → ¬ Disjoint C (S i))
    (j : ℕ) (I : Finset ι) (M R : Finset α) (size : I.card = j + 1)
    (clean : ∀ i ∈ I, Disjoint M (S i))
    (apart : ∀ i ∈ I, ∀ k ∈ I, i ≠ k → S i ∩ S k ⊆ R)
    (room : ∀ i ∈ I, (S i \ R).card ≤ boxQuota b (j + 1)) :
    breakerToMove X b T M R := by
  classical
  choose P hP hPc using fun i : ι => Finset.exists_subset_card_eq
    (s := S i \ R) (min_le_right (b / (j + 1)) (S i \ R).card)
  let U := I.biUnion P
  have hU : U ⊆ freeElems X M R := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hs, hr⟩ := Finset.mem_sdiff.mp (hP i hx)
    refine Finset.mem_sdiff.mpr ⟨onBoard i hs, ?_⟩
    simpa only [Finset.mem_union, not_or] using
      And.intro (fun hm => Finset.disjoint_left.mp (clean i hi) hm hs) hr
  have hUc : U.card ≤ b := calc
    U.card ≤ ∑ i ∈ I, (P i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ I, b / (j + 1) := Finset.sum_le_sum fun i _ => (hPc i) ▸ min_le_left _ _
    _ = (j + 1) * (b / (j + 1)) := by simp [size]
    _ ≤ b := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  obtain ⟨A, hUA, hAX, hAc⟩ := pad_claim hU hUc
  refine ⟨A, hAX, hAc, ?_⟩
  have smaller (i : ι) (hi : i ∈ I) : (S i \ (R ∪ A)).card ≤ boxQuota b j := by
    have sub : S i \ (R ∪ A) ⊆ (S i \ R) \ P i := by
      intro x hx
      obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
        ⟨hs, fun hr => hn (Finset.mem_union_left _ hr)⟩,
        fun hp => hn (Finset.mem_union_right _ (hUA (Finset.mem_biUnion.mpr ⟨i, hi, hp⟩)))⟩
    have hc := Finset.card_le_card sub
    rw [Finset.card_sdiff_of_subset (hP i), hPc i] at hc
    have prev := room i hi
    simp only [boxQuota] at prev
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
  cases j with
  | zero =>
    have allTaken : S v \ (R ∪ A) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (smaller v hv))
    exact not_force_blocked (hit v) (clean v hv) (Finset.sdiff_eq_empty_iff_subset.mp allTaken)
  | succ j =>
    apply refute_move (fun won => hit v M won (clean v hv))
    intro e he
    have heR : e ∉ R := fun h => (Finset.mem_sdiff.mp he).2
      (Finset.mem_union_right _ (Finset.mem_union_left _ h))
    have del : ∃ i ∈ I, ∀ k ∈ I, k ≠ i → e ∉ S k := by
      by_cases bad : ∃ i ∈ I, e ∈ S i
      · obtain ⟨i, hi, hei⟩ := bad
        exact ⟨i, hi, fun k hk hki hek => heR (apart k hk i hi hki
          (Finset.mem_inter.mpr ⟨hek, hei⟩))⟩
      · exact ⟨v, hv, fun k hk _ hek => bad ⟨k, hk, hek⟩⟩
    obtain ⟨i, hi, hsafe⟩ := del
    refine box_strategy S onBoard hit j (I.erase i) (insert e M) (R ∪ A) ?_ ?_ ?_ ?_
    · rw [Finset.card_erase_of_mem hi, size]; omega
    · intro k hk
      obtain ⟨hne, hin⟩ := Finset.mem_erase.mp hk
      rw [Finset.disjoint_left]
      intro x hx hs
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hsafe k hin hne hs
      · exact Finset.disjoint_left.mp (clean k hin) hx hs
    · intro k hk l hl hkl x hx
      exact Finset.mem_union_left _ (apart k (Finset.mem_of_mem_erase hk) l
        (Finset.mem_of_mem_erase hl) hkl hx)
    · exact fun k hk => smaller k (Finset.mem_of_mem_erase hk)
termination_by j

private def star {n : ℕ} (x : Fin n) : Finset (Sym2 (Fin n)) :=
  (completeBoard n).filter (x ∈ ·)

private theorem star_card {n : ℕ} (x : Fin n) : (star x).card ≤ n := by
  classical
  have h : star x ⊆ Finset.univ.image (fun y : Fin n => s(x, y)) := by
    intro e he
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he).2
    exact Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
  simpa using (Finset.card_le_card h).trans Finset.card_image_le

private theorem hit_star {n : ℕ} [Nontrivial (Fin n)] (v : Fin n)
    (C : Finset (Sym2 (Fin n))) (h : HamiltonianTarget n C) : ¬ Disjoint C (star v) := by
  let G := SimpleGraph.fromEdgeSet (C : Set (Sym2 (Fin n)))
  have hg : G.IsHamiltonian := h
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hg.connected.preconnected v w
  have adj : ∃ u, G.Adj v u := by
    cases p with
    | nil => exact (hw rfl).elim
    | cons h _ => exact ⟨_, h⟩
  obtain ⟨u, hu⟩ := adj
  intro hd
  apply Finset.disjoint_left.mp hd (show s(v, u) ∈ C from hu.1)
  apply Finset.mem_filter.mpr
  exact ⟨by simpa [completeBoard] using hu.ne, by simp⟩

private def covered {n : ℕ} (I : Finset (Fin n)) (R : Finset (Sym2 (Fin n))) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, x ≠ y → s(x, y) ∈ R

private theorem covered_apart {n : ℕ} {I : Finset (Fin n)} {R : Finset (Sym2 (Fin n))}
    (h : covered I R) (v : Fin n) (hv : v ∈ I) (w : Fin n) (hw : w ∈ I) (hne : v ≠ w) :
    star v ∩ star w ⊆ R := by
  intro e he
  rcases Finset.mem_inter.mp he with ⟨a, b⟩
  rw [(Sym2.mem_and_mem_iff hne).mp ⟨(Finset.mem_filter.mp a).2, (Finset.mem_filter.mp b).2⟩]
  exact h v hv w hw hne

private theorem covered_insert {n : ℕ} {I : Finset (Fin n)} {R : Finset (Sym2 (Fin n))}
    (x : Fin n) (h : covered I R) (hx : ∀ y ∈ I, s(x, y) ∈ R) : covered (insert x I) R := by
  intro a ha b hb hab
  by_cases ha' : a = x
  · subst a
    exact hx b ((Finset.mem_insert.mp hb).resolve_left hab.symm)
  · have haI := (Finset.mem_insert.mp ha).resolve_left ha'
    by_cases hb' : b = x
    · subst b
      rw [show s(a, x) = s(x, a) from Sym2.eq_swap]
      exact hx a haI
    · exact h a haI b ((Finset.mem_insert.mp hb).resolve_left hb') hab

private theorem fresh_pair {n : ℕ} (I : Finset (Fin n)) (M : Finset (Sym2 (Fin n)))
    (enough : I.card + 2 * M.card + 2 ≤ n) :
    ∃ x y : Fin n, x ≠ y ∧ x ∉ I ∧ y ∉ I ∧ Disjoint M (star x) ∧ Disjoint M (star y) := by
  classical
  let U := M.biUnion Sym2.toFinset
  have hU : U.card ≤ 2 * M.card := calc
    U.card ≤ ∑ e ∈ M, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ M, 2 := Finset.sum_le_sum fun e _ => by
      rw [Sym2.card_toFinset]
      split <;> decide
    _ = 2 * M.card := by simp [Nat.mul_comm]
  let F := Finset.univ \ (I ∪ U)
  have hF : 1 < F.card := by
    have h := Finset.card_union_le I U
    simp only [F, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hF
  have good (z : Fin n) (hz : z ∈ F) : z ∉ I ∧ Disjoint M (star z) := by
    have hn := (Finset.mem_sdiff.mp hz).2
    refine ⟨fun h => hn (Finset.mem_union_left _ h), Finset.disjoint_left.mpr ?_⟩
    intro e he hes
    exact hn (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨e, he, Sym2.mem_toFinset.mpr (Finset.mem_filter.mp hes).2⟩))
  exact ⟨x, y, hxy, (good x hx).1, (good y hy).1, (good x hx).2, (good y hy).2⟩

private theorem pair_star {n : ℕ} {v w : Fin n} (h : v ≠ w) : s(v, w) ∈ star v := by
  exact Finset.mem_filter.mpr ⟨by simpa [completeBoard] using h, by simp⟩

-- Build the independent boxes as vertex stars: Breaker first occupies every overlap.
private theorem grow_clique {n b m : ℕ} [Nontrivial (Fin n)] (hm : 0 < m)
    (hn : 3 * m + 2 ≤ n) (hb : 2 * m + 1 ≤ b) (hq : n ≤ boxQuota b m)
    (d : ℕ) (I : Finset (Fin n)) (M R : Finset (Sym2 (Fin n))) (count : I.card + d = m)
    (rounds : M.card ≤ I.card) (clique : covered I R) (clean : ∀ z ∈ I, Disjoint M (star z)) :
    breakerToMove (completeBoard n) b (HamiltonianTarget n) M R := by
  classical
  induction d generalizing I M R with
  | zero =>
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hs : I.card = j + 1 := by omega
    refine box_strategy star (fun i => Finset.filter_subset _ _) hit_star j I M R hs clean
      (covered_apart clique) ?_
    intro i _
    exact (Finset.card_le_card Finset.sdiff_subset).trans
      ((star_card i).trans (by simpa only [hj] using hq))
  | succ d ih =>
    obtain ⟨x, y, hxy, hx, hy, hcX, hcY⟩ := fresh_pair I M (by omega)
    let K := insert x I
    let J := insert y K
    have hyK : y ∉ K := by simpa [K] using And.intro hxy.symm hy
    have ck : K.card = I.card + 1 := Finset.card_insert_of_notMem hx
    have cj : J.card = I.card + 2 := by simp only [J, Finset.card_insert_of_notMem hyK, ck]
    let edges := I.image (fun w => s(x, w)) ∪ K.image (fun w => s(y, w))
    let free := freeElems (completeBoard n) M R
    have budget : (edges ∩ free).card ≤ b := by
      have h1 := Finset.card_union_le (I.image (fun w => s(x, w))) (K.image (fun w => s(y, w)))
      have h2 : (I.image (fun w => s(x, w))).card ≤ I.card := Finset.card_image_le
      have h3 : (K.image (fun w => s(y, w))).card ≤ K.card := Finset.card_image_le
      exact (Finset.card_le_card Finset.inter_subset_left).trans (show edges.card ≤ b by
        dsimp only [edges]; omega)
    obtain ⟨A, hreq, hA, hAc⟩ :=
      pad_claim (show edges ∩ free ⊆ free from Finset.inter_subset_right) budget
    refine ⟨A, hA, hAc, ?_⟩
    have addEdge (v w : Fin n) (hne : v ≠ w) (hv : Disjoint M (star v))
        (hp : s(v, w) ∈ edges) : s(v, w) ∈ R ∪ A := by
      by_cases hr : s(v, w) ∈ R
      · exact Finset.mem_union_left _ hr
      · apply Finset.mem_union_right _
        apply hreq (Finset.mem_inter.mpr ⟨hp, ?_⟩)
        have hs := pair_star hne
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hs).1, fun h =>
          (Finset.mem_union.mp h).elim (fun hm' => Finset.disjoint_left.mp hv hm' hs) hr⟩
    have newClique : covered J (R ∪ A) := by
      apply covered_insert y
      · apply covered_insert x
        · exact fun a ha c hc hne => Finset.mem_union_left _ (clique a ha c hc hne)
        · intro w hw
          exact addEdge x w (fun h => hx (h ▸ hw)) hcX
            (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩))
      · intro w hw
        exact addEdge y w (fun h => hyK (h ▸ hw)) hcY
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩))
    have cleanJ (v : Fin n) (hv : v ∈ J) : Disjoint M (star v) := by
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hcY
      · rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hcX
        · exact clean _ hv
    apply refute_move (fun won => hit_star x M won hcX)
    intro e he
    have heR : e ∉ R ∪ A := fun hr => (Finset.mem_sdiff.mp he).2 (Finset.mem_union_right _ hr)
    have drop : ∃ z ∈ J, ∀ i ∈ J, i ≠ z → e ∉ star i := by
      by_cases hbad : ∃ z ∈ J, e ∈ star z
      · obtain ⟨z, hz, hez⟩ := hbad
        exact ⟨z, hz, fun i hi hne hei => heR (covered_apart newClique i hi z hz hne
          (Finset.mem_inter.mpr ⟨hei, hez⟩))⟩
      · exact ⟨y, Finset.mem_insert_self _ _, fun i hi _ hei => hbad ⟨i, hi, hei⟩⟩
    obtain ⟨z, hz, safe⟩ := drop
    have cnext : (J.erase z).card = I.card + 1 := by rw [Finset.card_erase_of_mem hz, cj]; omega
    apply ih (J.erase z) (insert e M) (R ∪ A) (by omega) (by
      have h := Finset.card_insert_le e M
      omega) (fun a ha c hc hne => newClique a (Finset.mem_of_mem_erase ha) c
        (Finset.mem_of_mem_erase hc) hne)
    intro i hi
    obtain ⟨hne, hin⟩ := Finset.mem_erase.mp hi
    refine Finset.disjoint_left.mpr fun f hf hs => ?_
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact safe i hin hne hs
    · exact Finset.disjoint_left.mp (cleanJ i hin) hf hs

private theorem finite_breaker_bound {n b m : ℕ} [Nontrivial (Fin n)] (hm : 0 < m)
    (hn : 3 * m + 2 ≤ n) (hb : 2 * m + 1 ≤ b) (hq : n ≤ boxQuota b m) :
    ¬ MakerWinsBreakerFirst (completeBoard n) b (HamiltonianTarget n) := by
  have h := grow_clique hm hn hb hq m ∅ ∅ ∅ (by simp) (by simp) (by simp [covered]) (by simp)
  obtain ⟨A, hA, hc, lose⟩ := h
  intro win
  apply lose
  simpa using win A (by simpa [freeElems] using hA) (by simpa [freeElems] using hc)

private theorem boxQuota_harmonic (b m : ℕ) :
    (b : ℝ) * (harmonic m : ℝ) ≤ (boxQuota b m : ℝ) + m := by
  induction m with
  | zero => simp [boxQuota]
  | succ m ih =>
    have hd : 0 < (m + 1 : ℝ) := by positivity
    have hnat : b < (b / (m + 1) + 1) * (m + 1) := by
      have hr : b % (m + 1) < m + 1 := Nat.mod_lt _ (by omega)
      calc
        b = (m + 1) * (b / (m + 1)) + b % (m + 1) := (Nat.div_add_mod _ _).symm
        _ < (m + 1) * (b / (m + 1)) + (m + 1) := Nat.add_lt_add_left hr _
        _ = _ := by ring
    have hreal : (b : ℝ) / (m + 1) ≤ (b / (m + 1) : ℕ) + (1 : ℝ) := by
      apply (div_le_iff₀ hd).mpr
      exact_mod_cast hnat.le
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, boxQuota, Nat.cast_add]
    push_cast
    rw [mul_add, ← div_eq_mul_inv]
    linarith

private theorem quota_of_log {n m b : ℕ} (H : (n : ℝ) + m ≤ b * Real.log (m + 1)) :
    n ≤ boxQuota b m := by
  have hl := log_add_one_le_harmonic m
  push_cast at hl
  have h := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg b : 0 ≤ (b : ℝ))
  have hq := boxQuota_harmonic b m
  exact_mod_cast (show (n : ℝ) ≤ boxQuota b m by linarith)

private theorem breaker_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, (1 + ε) * n / Real.log n ≤ b →
      ¬ MakerWinsBreakerFirst (completeBoard n) b (HamiltonianTarget n) := by
  let q := (1 + ε / 2) / (1 + ε)
  let c : ℝ := min (ε / 2) (1 / 6)
  have hd : 0 < 1 + ε := by linarith
  have hq : 0 < q := div_pos (by linarith) hd
  have hq' : q < 1 := (div_lt_one hd).mpr (by linarith)
  have hqe : q * (1 + ε) = 1 + ε / 2 := div_mul_cancel₀ _ hd.ne'
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hce : c ≤ ε / 2 := min_le_left _ _
  have hc6 : c ≤ 1 / 6 := min_le_right _ _
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hbound := hcast.eventually ((isLittleO_log_rpow_atTop (sub_pos.mpr hq')).bound hc)
  filter_upwards [hbound, (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1,
    eventually_ge_atTop 6] with n hn hL hn6
  intro b hb
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnp : 0 < (n : ℝ) := by linarith
  change 1 ≤ Real.log n at hL
  have hLp : 0 < Real.log n := by linarith
  let z := (n : ℝ) ^ q
  let m := ⌊z⌋₊
  have hz : 1 ≤ z := Real.one_le_rpow hn1 hq.le
  have hm : 0 < m := by exact Nat.floor_pos.mpr hz
  have hmf : (m : ℝ) ≤ z := Nat.floor_le (by linarith : 0 ≤ z)
  have hprod : z * (n : ℝ) ^ (1 - q) = n := by
    rw [show z = (n : ℝ) ^ q from rfl, ← Real.rpow_add hnp, show q + (1 - q) = 1 by ring,
      Real.rpow_one]
  change ‖Real.log (n : ℝ)‖ ≤ c * ‖(n : ℝ) ^ (1 - q)‖ at hn
  rw [Real.norm_eq_abs, abs_of_pos hLp, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hnp _)] at hn
  have hzl : z * Real.log n ≤ c * n := calc
    _ ≤ z * (c * (n : ℝ) ^ (1 - q)) := mul_le_mul_of_nonneg_left hn (by linarith)
    _ = c * n := by rw [mul_left_comm, hprod]
  have hzc : z ≤ c * n := (le_mul_of_one_le_right (by linarith : 0 ≤ z) hL).trans hzl
  have h6n := mul_le_mul_of_nonneg_right hc6 hnp.le
  have hen := mul_le_mul_of_nonneg_right hce hnp.le
  have hbig : 3 * m + 2 ≤ n := by
    have h6 : (6 : ℝ) ≤ n := by exact_mod_cast hn6
    exact_mod_cast (show 3 * (m : ℝ) + 2 ≤ n by linarith)
  have hbl := (div_le_iff₀ hLp).mp hb
  have hbb : 2 * m + 1 ≤ b := by
    have hsm := mul_le_mul_of_nonneg_right (show 2 * (m : ℝ) + 1 ≤ 3 * z by linarith) hLp.le
    have hscaled : 3 * (z * Real.log n) ≤ n := by linarith only [hzl, h6n, hnp]
    have hεn := mul_nonneg hε.le hnp.le
    have le : (2 * (m : ℝ) + 1) * Real.log n ≤ (b : ℝ) * Real.log n := by
      linarith only [hsm, hscaled, hεn, hbl]
    exact_mod_cast (le_of_mul_le_mul_right le hLp)
  have hlog : q * Real.log n ≤ Real.log ((m : ℝ) + 1) := by
    rw [← Real.log_rpow hnp]
    exact Real.log_le_log (Real.rpow_pos_of_pos hnp _) (Nat.lt_floor_add_one z).le
  have hqsum : (n : ℝ) + m ≤ b * Real.log ((m : ℝ) + 1) := calc
    _ ≤ (1 + ε / 2) * n := by linarith
    _ = q * ((1 + ε) * n) := by rw [← mul_assoc, hqe]
    _ ≤ q * (b * Real.log n) := mul_le_mul_of_nonneg_left hbl hq.le
    _ = b * (q * Real.log n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  exact finite_breaker_bound hm hbig hbb (quota_of_log hqsum)

-- Count overlapping Breaker edges only once when estimating danger on a set of vertices.
private def watched {ι α : Type*} [DecidableEq α] (S : ι → Finset α) (R : Finset α)
    (I : Finset ι) : Finset α := I.biUnion fun x => S x ∩ R

private def danger {ι α : Type*} [DecidableEq α] (S : ι → Finset α) (R : Finset α)
    (fee : ι → ℝ) (I : Finset ι) : ℝ := ((watched S R I).card : ℝ) - ∑ x ∈ I, fee x

private def score {ι α : Type*} [DecidableEq α] (S : ι → Finset α) (R : Finset α)
    (fee : ι → ℝ) (x : ι) : ℝ := ((S x ∩ R).card : ℝ) - fee x

private theorem danger_le_sum {ι α : Type*} [DecidableEq α] (S : ι → Finset α) (R : Finset α)
    (fee : ι → ℝ) (I : Finset ι) : danger S R fee I ≤ ∑ x ∈ I, score S R fee x := by
  simp only [danger, score, Finset.sum_sub_distrib, sub_le_sub_iff_right]
  exact_mod_cast (Finset.card_biUnion_le (s := I) (t := fun x => S x ∩ R))

private theorem danger_insert {ι α : Type*} [DecidableEq α] [DecidableEq ι]
    (S : ι → Finset α) (R : Finset α) (fee : ι → ℝ) (I : Finset ι) (x : ι) (hx : x ∉ I)
    (pairs : ∀ i ∈ I, (S i ∩ S x).card ≤ 1) :
    danger S R fee I + score S R fee x - I.card ≤ danger S R fee (insert x I) := by
  let U := watched S R I
  let V := S x ∩ R
  have overlap : (U ∩ V).card ≤ I.card := calc
    _ ≤ (I.biUnion fun i => S i ∩ S x).card := Finset.card_le_card (by
      intro e he
      obtain ⟨hu, hv⟩ := Finset.mem_inter.mp he
      obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hei).1, (Finset.mem_inter.mp hv).1⟩⟩)
    _ ≤ ∑ i ∈ I, (S i ∩ S x).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ I, 1 := Finset.sum_le_sum pairs
    _ = _ := by simp
  have sumCard := Finset.card_union_add_card_inter U V
  have hc : U.card + V.card ≤ (V ∪ U).card + I.card := by
    rw [Finset.union_comm V U]; omega
  have hc' : (U.card : ℝ) + V.card ≤ (V ∪ U).card + (I.card : ℝ) := by exact_mod_cast hc
  simp only [danger, score, watched, Finset.biUnion_insert, Finset.sum_insert hx]
  dsimp only [U, V, watched] at hc'
  linarith

private theorem danger_round {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (S : ι → Finset α) (R A : Finset α) (fee : ι → ℝ) (x : ι) (β : ℝ) (I : Finset ι) :
    danger S (R ∪ A) (fun i => fee i + if i = x then β else 0) I ≤
      danger S R fee I + A.card - (if x ∈ I then β else 0) := by
  classical
  have sub : watched S (R ∪ A) I ⊆ watched S R I ∪ A := by
    intro e he
    obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨hs, hr⟩ := Finset.mem_inter.mp he
    rcases Finset.mem_union.mp hr with hr | ha
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_inter.mpr ⟨hs, hr⟩⟩)
    · exact Finset.mem_union_right _ ha
  have hc := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have hr : ((watched S (R ∪ A) I).card : ℝ) ≤ (watched S R I).card + (A.card : ℝ) := by
    exact_mod_cast hc
  simp only [danger, Finset.sum_add_distrib, Finset.sum_ite_eq'] at *
  linarith

private def ceilingAt (C β : ℝ) (k j : ℕ) : ℝ :=
  C + (k - (j : ℝ)) + β * ((harmonic (k - 1) : ℝ) - (harmonic (j - 1) : ℝ))

private theorem ceiling_step (C β : ℝ) (k j : ℕ) (hj : 0 < j) :
    ceilingAt C β k j = ceilingAt C β k (j + 1) + 1 + β / j := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp [ceilingAt, harmonic_succ, div_eq_mul_inv]
  ring

private theorem danger_bound_round {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (S : ι → Finset α) (R A : Finset α) (fee : ι → ℝ) (x : ι) (active : Finset ι)
    (C β : ℝ) (k : ℕ) (hx : x ∈ active) (hfee : ∀ i, 0 ≤ fee i) (hb : 0 ≤ β)
    (hA : (A.card : ℝ) ≤ β) (total : ((R ∪ A).card : ℝ) ≤ k * C)
    (maximal : ∀ i ∈ active, score S R fee i ≤ score S R fee x)
    (linear : ∀ i, i ≠ x → (S i ∩ S x).card ≤ 1)
    (before : ∀ I ⊆ active, 0 < I.card → I.card ≤ k →
      danger S R fee I ≤ I.card * ceilingAt C β k I.card)
    (I : Finset ι) (sub : I ⊆ active) (hi : 0 < I.card) (hik : I.card ≤ k) :
    danger S (R ∪ A) (fun i => fee i + if i = x then β else 0) I ≤
      I.card * ceilingAt C β k I.card := by
  have hj : 0 < (I.card : ℝ) := by exact_mod_cast hi
  have hr := danger_round S R A fee x β I
  by_cases inI : x ∈ I
  · simp only [inI, ↓reduceIte] at hr
    linarith [before I sub hi hik]
  simp only [inI, ↓reduceIte] at hr
  by_cases last : I.card = k
  · have hs : watched S (R ∪ A) I ⊆ R ∪ A := by
      intro e he
      obtain ⟨i, _, h⟩ := Finset.mem_biUnion.mp he
      exact (Finset.mem_inter.mp h).2
    have hcount : ((watched S (R ∪ A) I).card : ℝ) ≤ (R ∪ A).card := by
      exact_mod_cast Finset.card_le_card hs
    have hsum : 0 ≤ ∑ i ∈ I, (fee i + if i = x then β else 0) :=
      Finset.sum_nonneg fun i _ => add_nonneg (hfee i) (by split <;> positivity)
    simp only [danger, last, ceilingAt, sub_self, mul_zero, add_zero]
    linarith
  have hJ := before (insert x I) (Finset.insert_subset hx sub) (by
    rw [Finset.card_insert_of_notMem inI]; omega) (by rw [Finset.card_insert_of_notMem inI]; omega)
  rw [Finset.card_insert_of_notMem inI, Nat.cast_add, Nat.cast_one] at hJ
  have hsub := danger_insert S R fee I x inI (fun i hi => linear i (fun h => inI (h ▸ hi)))
  have hscore : danger S R fee I ≤ I.card * score S R fee x := calc
    _ ≤ ∑ i ∈ I, score S R fee i := danger_le_sum _ _ _ _
    _ ≤ ∑ _i ∈ I, score S R fee x := Finset.sum_le_sum fun i hi => maximal i (sub hi)
    _ = _ := by simp
  let t := danger S R fee I / I.card
  have htm : t * I.card = danger S R fee I := div_mul_cancel₀ _ hj.ne'
  have ht : t ≤ score S R fee x := (div_le_iff₀ hj).mpr (by simpa [mul_comm] using hscore)
  let E := ceilingAt C β k (I.card + 1)
  have havg : t ≤ E + 1 := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_right h (show 0 < (I.card : ℝ) + 1 by linarith)
    dsimp only [E] at hh
    linarith only [hh, hJ, hsub, htm, ht]
  have hh := mul_le_mul_of_nonneg_right havg hj.le
  have hcancel := div_mul_cancel₀ β hj.ne'
  rw [ceiling_step C β k I.card hi]
  dsimp only [E] at hh
  linarith only [hh, htm, hr, hcancel, hA]

-- Average the surviving bad-pair potential over all admissible second endpoints.
private theorem endpoint_choice {V ι : Type*} [DecidableEq V] (v : V)
    (E : Finset V) (hE : E.Nonempty) (alive : Finset ι) (S U : ι → Finset V)
    (p : ι → ℝ) (rem : ι → ℕ) (hp : ∀ i ∈ alive, 0 ≤ p i)
    (cost : ∀ i ∈ alive, ((E ∩ U i).card : ℝ) ≤ E.card * p i)
    (debt : ∀ i ∈ alive, v ∈ S i → 0 < rem i) :
    ∃ u ∈ E, (∑ i ∈ alive.filter (fun i => v ∉ S i ∨ u ∈ U i),
      p i ^ (if v ∈ S i then rem i - 1 else rem i)) ≤ ∑ i ∈ alive, p i ^ rem i := by
  classical
  let w (i : ι) (u : V) : ℝ :=
    if v ∈ S i then (if u ∈ U i then p i ^ (rem i - 1) else 0) else p i ^ rem i
  have row (i : ι) (hi : i ∈ alive) : ∑ u ∈ E, w i u ≤ ∑ _u ∈ E, p i ^ rem i := by
    by_cases hv : v ∈ S i
    · have he : E.filter (fun u => u ∈ U i) = E ∩ U i := by ext u; simp
      have hcnt : ∑ u ∈ E, w i u = ((E ∩ U i).card : ℝ) * p i ^ (rem i - 1) := by
        simp only [w, hv, ↓reduceIte, ← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul]
      rw [hcnt, Finset.sum_const, nsmul_eq_mul]
      have hpow : p i ^ rem i = p i ^ (rem i - 1) * p i := by
        have h := debt i hi hv
        conv_lhs => rw [show rem i = (rem i - 1) + 1 by omega, pow_succ]
      rw [hpow]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_right (cost i hi) (pow_nonneg (hp i hi) (rem i - 1))
    · simp [w, hv]
  have av : ∑ u ∈ E, ∑ i ∈ alive, w i u ≤ ∑ _u ∈ E, ∑ i ∈ alive, p i ^ rem i := by
    rw [Finset.sum_comm (s := E), Finset.sum_comm (s := E)]
    exact Finset.sum_le_sum row
  have choice : ∃ u ∈ E, ∑ i ∈ alive, w i u ≤ ∑ i ∈ alive, p i ^ rem i := by
    by_contra! hn
    exact (not_lt_of_ge av) (Finset.sum_lt_sum_of_nonempty hE hn)
  obtain ⟨u, hu, h⟩ := choice
  refine ⟨u, hu, ?_⟩
  rw [Finset.sum_filter]
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h1 : v ∈ S i <;> by_cases h2 : u ∈ U i <;> simp [w, h1, h2]

private theorem no_survivor {ι : Type*} (alive : Finset ι) (p : ι → ℝ) (rem : ι → ℕ)
    (budget : ∑ i ∈ alive, p i ^ rem i < 1) (paid : ∀ i ∈ alive, rem i = 0) : alive = ∅ := by
  classical
  by_contra hn
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  have h : ∑ j ∈ alive, p j ^ rem j = (alive.card : ℝ) := calc
    _ = ∑ _j ∈ alive, (1 : ℝ) := Finset.sum_congr rfl fun j hj => by rw [paid j hj, pow_zero]
    _ = _ := by simp
  have := Finset.card_pos.mpr ⟨i, hi⟩
  rw [h] at budget
  exact (not_lt_of_ge (show (1 : ℝ) ≤ alive.card by exact_mod_cast this)) budget

private def arena {n : ℕ} (M : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (M : Set (Sym2 (Fin n)))

/-- **External neighbourhood of a vertex set.** For a natural number $n$, let $M$ be a set of
unordered pairs of vertices of $\{0,\ldots,n-1\}$ and let $I$ be a set of these vertices.
The external neighbourhood consists of all vertices outside $I$ paired in $M$ with at least
one vertex of $I$. Pairs with equal endpoints do not contribute. -/
@[expose] public noncomputable def outside {n : ℕ} (M : Finset (Sym2 (Fin n)))
    (I : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact (Finset.univ \ I).filter fun y => ∃ x ∈ I,
    (SimpleGraph.fromEdgeSet (M : Set (Sym2 (Fin n)))).Adj x y

private def expands {n : ℕ} (M : Finset (Sym2 (Fin n))) (k : ℕ) : Prop :=
  ∀ I : Finset (Fin n), 0 < I.card → I.card ≤ k → 2 * I.card ≤ (outside M I).card

private theorem arena_mono {n : ℕ} {M M' : Finset (Sym2 (Fin n))} (h : M ⊆ M') :
    arena M ≤ arena M' := fun _ _ hxy => ⟨h hxy.1, hxy.2⟩

private theorem expands_mono {n k : ℕ} {M M' : Finset (Sym2 (Fin n))} (h : M ⊆ M')
    (hm : expands M k) : expands M' k := by
  classical
  intro I hI hk
  apply (hm I hI hk).trans (Finset.card_le_card ?_)
  intro y hy
  obtain ⟨hy, x, hx, he⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨hy, x, hx, arena_mono h he⟩

private noncomputable def component {n : ℕ} (M : Finset (Sym2 (Fin n))) (v : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter ((arena M).Reachable v)

private theorem mem_component {n : ℕ} {M : Finset (Sym2 (Fin n))} {v w : Fin n} :
    w ∈ component M v ↔ (arena M).Reachable v w := by classical simp [component]

private theorem component_large {n k : ℕ} {M : Finset (Sym2 (Fin n))} (hm : expands M k)
    (v : Fin n) : k < (component M v).card := by
  classical
  let I := component M v
  have hI : 0 < I.card := Finset.card_pos.mpr ⟨v, mem_component.mpr .rfl⟩
  have hempty : outside M I = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hy, x, hx, hxy⟩ := Finset.mem_filter.mp hy
    exact (Finset.mem_sdiff.mp hy).2 (mem_component.mpr ((mem_component.mp hx).trans hxy.reachable))
  by_contra! h
  have hh := hm I hI h
  rw [hempty, Finset.card_empty] at hh
  omega

private theorem free_crossing {n : ℕ} {X Y : Finset (Fin n)} (dis : Disjoint X Y)
    (R : Finset (Sym2 (Fin n))) (count : R.card < X.card * Y.card) :
    ∃ x ∈ X, ∃ y ∈ Y, s(x, y) ∉ R := by
  classical
  let f (p : Fin n × Fin n) := s(p.1, p.2)
  let P := X ×ˢ Y
  have inj : Set.InjOn f (P : Set (Fin n × Fin n)) := by
    rintro ⟨x, y⟩ ha ⟨z, w⟩ hb he
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp ha
    obtain ⟨hz, hw⟩ := Finset.mem_product.mp hb
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (Finset.disjoint_left.mp dis hx hw).elim
  by_contra! all
  have sub : P.image f ⊆ R := by
    intro e he
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    exact all x hx y hy
  have hc := Finset.card_le_card sub
  rw [Finset.card_image_iff.mpr inj, Finset.card_product] at hc
  omega

private theorem connect_pick {n k : ℕ} {M R : Finset (Sym2 (Fin n))} (v : Fin n)
    (exp : expands M k) (small : R.card < k * k) (notAll : component M v ≠ Finset.univ) :
    ∃ e ∈ freeElems (completeBoard n) M R,
      (component M v).card < (component (insert e M) v).card := by
  classical
  obtain ⟨w, hw⟩ : ∃ w : Fin n, w ∉ component M v := by
    by_contra! h
    exact notAll (Finset.eq_univ_of_forall h)
  have dis : Disjoint (component M v) (component M w) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact hw (mem_component.mpr ((mem_component.mp hz).trans (mem_component.mp hz').symm))
  obtain ⟨x, hx, y, hy, hR⟩ := free_crossing dis R (small.trans_le
    (Nat.mul_le_mul (component_large exp v).le (component_large exp w).le))
  have hxy : x ≠ y := fun h => Finset.disjoint_left.mp dis (h ▸ hx) hy
  have hyv : y ∉ component M v := fun h => Finset.disjoint_left.mp dis h hy
  have hM : s(x, y) ∉ M := fun h => hyv (mem_component.mpr ((mem_component.mp hx).trans
    (show (arena M).Adj x y from ⟨h, hxy⟩).reachable))
  let e := s(x, y)
  have reach : component M v ⊆ component (insert e M) v := by
    intro a ha
    apply mem_component.mpr
    exact (mem_component.mp ha).mono (arena_mono (Finset.subset_insert _ _))
  refine ⟨e, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (pair_star hxy)).1,
    fun h => (Finset.mem_union.mp h).elim hM hR⟩, Finset.card_lt_card ?_⟩
  apply Finset.ssubset_iff_subset_ne.mpr ⟨reach, ?_⟩
  intro h
  apply hyv
  rw [h]
  exact mem_component.mpr ((mem_component.mp (reach hx)).trans
    (show (arena (insert e M)).Adj x y from ⟨Finset.mem_insert_self _ _, hxy⟩).reachable)

private theorem connect_stage {n k b : ℕ} {T : Finset (Sym2 (Fin n)) → Prop} (v : Fin n)
    (d : ℕ) (M R : Finset (Sym2 (Fin n))) (exp : expands M k)
    (time : n - (component M v).card ≤ d) (budget : R.card + d * b < k * k)
    (finish : ∀ M' R' : Finset (Sym2 (Fin n)), expands M' k → component M' v = Finset.univ →
      R'.card ≤ R.card + d * b → MakerCanForce (completeBoard n) b T M' R') :
    MakerCanForce (completeBoard n) b T M R := by
  classical
  induction d generalizing M R with
  | zero =>
    have done : component M v = Finset.univ := by
      by_contra hn
      have h : (component M v).card < n := by
        simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hn)
      omega
    exact finish M R exp done (Nat.le_add_right _ _)
  | succ d ih =>
    by_cases done : component M v = Finset.univ
    · exact finish M R exp done (Nat.le_add_right _ _)
    obtain ⟨e, he, grow⟩ := connect_pick (R := R) v exp
      ((Nat.le_add_right _ _).trans_lt budget) done
    apply MakerCanForce.move M R e he
    intro A _ hAc
    have ha : A.card ≤ b := hAc.trans_le (min_le_left _ _)
    have hc := Finset.card_union_le R A
    rw [Nat.succ_mul] at budget finish
    refine ih (insert e M) (R ∪ A) (expands_mono (Finset.subset_insert _ _) exp)
      (by omega) (by omega) ?_
    intro m r hm hr hbudget
    exact finish m r hm hr (by omega)

private theorem danger_start {ι α : Type*} [DecidableEq α] (S : ι → Finset α)
    (first : Finset α) (C β : ℝ) (k : ℕ) (hb : 0 ≤ β) (budget : (first.card : ℝ) ≤ C)
    (I : Finset ι) (hi : 0 < I.card) (hk : I.card ≤ k) :
    danger S first (fun _ => 0) I ≤ I.card * ceilingAt C β k I.card := by
  have hsub : watched S first I ⊆ first := by
    intro e he
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_inter.mp hi).2
  have hh : (harmonic (I.card - 1) : ℝ) ≤ harmonic (k - 1) := by
    have mono : Monotone harmonic := monotone_nat_of_le_succ fun j => by
      rw [harmonic_succ]
      exact le_add_of_nonneg_right (by positivity)
    exact_mod_cast mono (Nat.sub_le_sub_right hk 1)
  have hi' : (1 : ℝ) ≤ I.card := by exact_mod_cast hi
  have hk' : (I.card : ℝ) ≤ k := by exact_mod_cast hk
  have henv : C ≤ ceilingAt C β k I.card := by
    unfold ceilingAt
    linarith [mul_nonneg hb (sub_nonneg.mpr hh)]
  have hpos := (Nat.cast_nonneg first.card : (0 : ℝ) ≤ first.card).trans (budget.trans henv)
  have hpay := mul_le_mul_of_nonneg_right hi' hpos
  have hcount : ((watched S first I).card : ℝ) ≤ first.card := by
    exact_mod_cast Finset.card_le_card hsub
  simp only [danger, Finset.sum_const_zero, sub_zero]
  linarith

private theorem danger_readout {ι α : Type*} [DecidableEq α] (S : ι → Finset α)
    (R : Finset α) (fee : ι → ℝ) (active : Finset ι) (C β : ℝ) {k : ℕ} (hk : 0 < k)
    (bound : ∀ I ⊆ active, 0 < I.card → I.card ≤ k →
      danger S R fee I ≤ I.card * ceilingAt C β k I.card) {x : ι} (hx : x ∈ active) :
    ((S x ∩ R).card : ℝ) ≤ fee x + C + (k - 1 : ℝ) + β * (harmonic (k - 1) : ℝ) := by
  classical
  have h := bound {x} (Finset.singleton_subset_iff.mpr hx) (by simp)
    (by simpa only [Finset.card_singleton] using (show 1 ≤ k by omega))
  simp only [danger, watched, Finset.singleton_biUnion, Finset.sum_singleton, Finset.card_singleton,
    Nat.cast_one, one_mul, ceilingAt, tsub_self, harmonic_zero, Rat.cast_zero, sub_zero] at h
  linarith

private theorem stars_linear {n : ℕ} (x y : Fin n) (hne : x ≠ y) : (star x ∩ star y).card ≤ 1 := by
  have h : star x ∩ star y ⊆ {s(x, y)} := by
    intro e he
    obtain ⟨hx, hy⟩ := Finset.mem_inter.mp he
    exact Finset.mem_singleton.mpr ((Sym2.mem_and_mem_iff hne).mp
      ⟨(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2⟩)
  simpa using Finset.card_le_card h

private theorem expansion_of_no_pair {n k : ℕ} (M : Finset (Sym2 (Fin n)))
    (room : 3 * k ≤ n)
    (hit : ∀ S T : Finset (Fin n), 0 < S.card → S.card ≤ k → T.card = 2 * S.card →
      Disjoint S T → ∃ x ∈ S, ∃ y ∉ S ∪ T, (arena M).Adj x y) : expands M k := by
  classical
  intro S hs hk
  by_contra! h
  have sub : outside M S ⊆ Finset.univ \ S := Finset.filter_subset _ _
  have top : 2 * S.card ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨T, hST, hTS, hcard⟩ := Finset.exists_subsuperset_card_eq sub h.le top
  have dis : Disjoint S T := Finset.disjoint_left.mpr fun y hy ht =>
    (Finset.mem_sdiff.mp (hTS ht)).2 hy
  obtain ⟨x, hx, y, hy, he⟩ := hit S T hs hk hcard dis
  have hys : y ∉ S := fun h => hy (Finset.mem_union_left _ h)
  exact hy (Finset.mem_union_right _ (hST (Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hys⟩, x, hx, he⟩)))

private noncomputable def pathHeight {n : ℕ} (M : Finset (Sym2 (Fin n))) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter fun t => ∃ p : List (Fin n),
    p.length = t ∧ p.Nodup ∧ p.IsChain (arena M).Adj).sup id

private theorem pathHeight_le {n : ℕ} (M : Finset (Sym2 (Fin n))) : pathHeight M ≤ n := by
  classical
  apply Finset.sup_le
  intro t ht
  exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)

private noncomputable def boosters {n : ℕ} (M : Finset (Sym2 (Fin n))) :
    Finset (Sym2 (Fin n)) := by
  classical
  exact (completeBoard n \ M).filter fun e => HamiltonianTarget n (insert e M) ∨
    pathHeight M < pathHeight (insert e M)

private theorem incidence_count {n : ℕ} (X : Finset (Fin n)) (F : Finset (Sym2 (Fin n))) :
    ∑ x ∈ X, (star x ∩ F).card ≤ 2 * F.card := by
  classical
  have col (e : Sym2 (Fin n)) : ∑ x ∈ X, (if x ∈ e then 1 else 0) ≤ 2 := by
    have hsub : X.filter (· ∈ e) ⊆ e.toFinset := fun _ hx =>
      Sym2.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
    calc
      _ = (X.filter (· ∈ e)).card := by simp
      _ ≤ e.toFinset.card := Finset.card_le_card hsub
      _ ≤ 2 := by rw [Sym2.card_toFinset]; split <;> decide
  calc
    _ ≤ ∑ x ∈ X, ∑ e ∈ F, (if x ∈ e then 1 else 0) := Finset.sum_le_sum fun x _ => by
      have hsub : star x ∩ F ⊆ F.filter (x ∈ ·) := by
        intro e he
        exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp he).2,
          (Finset.mem_filter.mp (Finset.mem_inter.mp he).1).2⟩
      simpa using Finset.card_le_card hsub
    _ = ∑ e ∈ F, ∑ x ∈ X, (if x ∈ e then 1 else 0) := Finset.sum_comm
    _ ≤ ∑ _e ∈ F, 2 := Finset.sum_le_sum fun e _ => col e
    _ = _ := by simp [Nat.mul_comm]

private theorem booster_count_of_endpoints {n k : ℕ} {M : Finset (Sym2 (Fin n))}
    (ends : Finset (Fin n)) (opposite : Fin n → Finset (Fin n)) (hends : k ≤ ends.card)
    (hopp : ∀ x ∈ ends, k ≤ (opposite x).card)
    (pairs : ∀ x ∈ ends, ∀ y ∈ opposite x, s(x, y) ∈ boosters M) :
    k * k ≤ 2 * (boosters M).card := by
  classical
  have lower (x : Fin n) (hx : x ∈ ends) : k ≤ (star x ∩ boosters M).card := by
    let f (y : Fin n) := s(x, y)
    have hf : Function.Injective f := by
      intro a b h
      rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨rfl, rfl⟩
      · exact h
      · rfl
    have sub : (opposite x).image f ⊆ star x ∩ boosters M := by
      intro e he
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
      have h := pairs x hx y hy
      have hb := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hb, by simp [f]⟩, h⟩
    have hc := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ hf] at hc
    exact (hopp x hx).trans hc
  calc
    _ ≤ ends.card * k := Nat.mul_le_mul_right k hends
    _ = ∑ _x ∈ ends, k := by simp
    _ ≤ ∑ x ∈ ends, (star x ∩ boosters M).card := Finset.sum_le_sum lower
    _ ≤ _ := incidence_count _ _

private theorem booster_stage {n k b : ℕ} (v : Fin n)
    (count : ∀ M : Finset (Sym2 (Fin n)), expands M k → component M v = Finset.univ →
      ¬ HamiltonianTarget n M → k * k ≤ 2 * (boosters M).card)
    (d : ℕ) (M R : Finset (Sym2 (Fin n))) (exp : expands M k) (conn : component M v = Finset.univ)
    (fuel : n + 1 - pathHeight M ≤ d) (budget : 2 * (R.card + d * b) < k * k) :
    MakerCanForce (completeBoard n) b (HamiltonianTarget n) M R := by
  classical
  induction d generalizing M R with
  | zero =>
    have h := pathHeight_le M
    omega
  | succ d ih =>
    by_cases won : HamiltonianTarget n M
    · exact early_win _ _ (hamiltonianTarget_mono _) _ _ won
    have cnt := count _ exp conn won
    have hlt : R.card < (boosters M).card := by omega
    obtain ⟨e, he, hr⟩ : ∃ e ∈ boosters M, e ∉ R := by
      by_contra! hs
      exact hlt.not_ge (Finset.card_le_card hs)
    obtain ⟨hboard, gains⟩ := Finset.mem_filter.mp he
    obtain ⟨hb, hm⟩ := Finset.mem_sdiff.mp hboard
    apply MakerCanForce.move M R e
      (Finset.mem_sdiff.mpr ⟨hb, fun h => (Finset.mem_union.mp h).elim hm hr⟩)
    intro A _ hAc
    rcases gains with won | more
    · exact early_win _ _ (hamiltonianTarget_mono _) _ _ won
    have ha : A.card ≤ b := hAc.trans_le (min_le_left _ _)
    have hs := Finset.card_union_le R A
    have conn' : component (insert e M) v = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro x
      have hx : x ∈ component M v := conn ▸ Finset.mem_univ _
      exact mem_component.mpr ((mem_component.mp hx).mono (arena_mono (Finset.subset_insert _ _)))
    rw [Nat.succ_mul d b] at budget
    have left : (R ∪ A).card + d * b ≤ R.card + (d * b + b) := by omega
    exact ih (insert e M) (R ∪ A) (expands_mono (Finset.subset_insert _ _) exp) conn'
      (by omega) ((Nat.mul_le_mul_left 2 left).trans_lt budget)

private theorem binom_bound {s n : ℕ} (hle : s ≤ n) :
    (n.choose s : ℝ) ≤ (Real.exp 1 / s * n) ^ s :=
  (Finset.single_le_sum (f := fun j => (n.choose j : ℝ)) (fun _ _ => Nat.cast_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_self s))).trans (Real.sum_choose_le_exp_pow hle)

private theorem mass_at_size {n s : ℕ} (hs : 0 < s) (hle : 2 * s ≤ n) {p : ℝ} (hp : 0 ≤ p)
    (small : (Real.exp 1 / s * n) ^ 3 * p ^ 12 ≤ 1 / 4) :
    (n.choose s : ℝ) * n.choose (2 * s) * p ^ (12 * s) ≤ (1 / 4 : ℝ) ^ s := by
  let q := Real.exp 1 / s * n
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have h1 := binom_bound (s := s) (n := n) (by omega)
  have h2 := binom_bound hle
  have hq2 : Real.exp 1 / ((2 * s : ℕ) : ℝ) * n ≤ q := by
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
    apply div_le_div_of_nonneg_left (Real.exp_pos _).le hs'
    exact_mod_cast (show s ≤ 2 * s by omega)
  have h22 : (n.choose (2 * s) : ℝ) ≤ q ^ (2 * s) :=
    h2.trans (pow_le_pow_left₀ (by positivity) hq2 _)
  calc
    _ ≤ (q ^ s * q ^ (2 * s)) * p ^ (12 * s) := mul_le_mul_of_nonneg_right
      (mul_le_mul h1 h22 (Nat.cast_nonneg _) (pow_nonneg hq _)) (pow_nonneg hp _)
    _ = (q ^ 3 * p ^ 12) ^ s := by
      conv_rhs => rw [mul_pow, ← pow_mul, ← pow_mul]
      rw [← pow_add, show s + 2 * s = 3 * s by omega]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) small _

private theorem geometric_budget (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 / 4 : ℝ) ^ (j + 1) < 1 := by
  have identity (m : ℕ) : 3 * (∑ j ∈ Finset.range m, (1 / 4 : ℝ) ^ (j + 1)) +
      (1 / 4 : ℝ) ^ m = 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ (1 / 4 : ℝ) m]
      linarith only [ih]
  have hp : 0 ≤ (1 / 4 : ℝ) ^ k := by positivity
  linarith [identity k]


private def leftAfter {V : Type*} [DecidableEq V] (r : V → ℕ) (v x : V) : ℕ :=
  if x = v then r x - 1 else r x

private theorem payment {V : Type*} [DecidableEq V] (r : V → ℕ) (v : V) (hv : 0 < r v)
    (S : Finset V) : (∑ x ∈ S, leftAfter r v x) + (if v ∈ S then 1 else 0) = ∑ x ∈ S, r x := by
  classical
  calc
    _ = (∑ x ∈ S, leftAfter r v x) + ∑ x ∈ S, (if x = v then 1 else 0) := by simp
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : x = v
      · subst x
        simp only [leftAfter, ↓reduceIte]
        omega
      · simp [leftAfter, h]

private def choices {n : ℕ} (v : Fin n) (R : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  (Finset.univ.erase v).filter fun y => s(v, y) ∉ R

private theorem enough_choices {n : ℕ} (v : Fin n) (R : Finset (Sym2 (Fin n))) :
    n ≤ (choices v R).card + (star v ∩ R).card + 1 := by
  classical
  let Z := (Finset.univ.erase v).filter fun y => s(v, y) ∈ R
  have inj : Function.Injective (fun y : Fin n => s(v, y)) := by
    intro y z he
    rcases Sym2.eq_iff.mp he with ⟨_, h⟩ | ⟨rfl, rfl⟩
    · exact h
    · rfl
  have hs : Z.image (fun y => s(v, y)) ⊆ star v ∩ R := by
    intro e he
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hy, hr⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_inter.mpr ⟨pair_star (Finset.ne_of_mem_erase hy).symm, hr⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ inj] at hc
  have H : (Finset.univ.erase v) ⊆ choices v R ∪ Z := by
    intro y hy
    by_cases h : s(v, y) ∈ R
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, h⟩)
  have h := (Finset.card_le_card H).trans (Finset.card_union_le _ _)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h
  omega

private abbrev challenge (n : ℕ) := Finset (Fin n) × Finset (Fin n)

private def live {n : ℕ} (i : challenge n) (M : Finset (Sym2 (Fin n))) : Prop :=
  ¬ ∃ x ∈ i.1, ∃ y ∉ i.1 ∪ i.2, (arena M).Adj x y

private noncomputable def problems (n k : ℕ) : Finset (challenge n) := by
  classical
  exact Finset.univ.filter fun i => 0 < i.1.card ∧ i.1.card ≤ k ∧ i.2.card = 2 * i.1.card

private noncomputable def weight {n : ℕ} (D : ℝ) (i : challenge n) : ℝ := 3 * i.1.card / D

private def feeFor {n : ℕ} (b : ℕ) (r : Fin n → ℕ) (x : Fin n) : ℝ := (12 - (r x : ℝ)) * b

private theorem pay_fee {n : ℕ} (b : ℕ) (r : Fin n → ℕ) (v : Fin n) (hv : 0 < r v) :
    feeFor b (leftAfter r v) = fun i => feeFor b r i + if i = v then (b : ℝ) else 0 := by
  funext i
  by_cases h : i = v
  · subst i
    simp only [feeFor, leftAfter, ↓reduceIte, Nat.cast_sub (show 1 ≤ r v by omega), Nat.cast_one]
    ring
  · simp [feeFor, leftAfter, h]

private theorem weight_bound {n k : ℕ} {D : ℝ} (hD : 0 < D) (E : Finset (Fin n))
    (enough : D ≤ E.card) {i : challenge n} (hi : i ∈ problems n k) :
    ((E ∩ (i.1 ∪ i.2)).card : ℝ) ≤ E.card * weight D i := by
  classical
  have h2 := (Finset.mem_filter.mp hi).2.2.2
  have hc := (Finset.card_le_card (Finset.inter_subset_right (s₁ := E) (s₂ := i.1 ∪ i.2))).trans
    (Finset.card_union_le _ _)
  have h : (E ∩ (i.1 ∪ i.2)).card ≤ 3 * i.1.card := by omega
  have hp : 0 ≤ weight D i := by unfold weight; positivity
  calc
    _ ≤ 3 * (i.1.card : ℝ) := by exact_mod_cast h
    _ = D * weight D i := by unfold weight; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right enough hp


private theorem expand_play {n k b t L : ℕ} {C D : ℝ} (ht : 0 < t) (hD : 0 < D)
    (cap : (L : ℝ) ≤ t * C)
    (space : D + 1 + 12 * b + C + (t - 1 : ℝ) + b * (harmonic (t - 1) : ℝ) ≤ n)
    (room : 3 * k ≤ n) {T : Finset (Sym2 (Fin n)) → Prop}
    (finish : ∀ M R, expands M k → R.card ≤ L → MakerCanForce (completeBoard n) b T M R)
    (d : ℕ) (r : Fin n → ℕ) (M R : Finset (Sym2 (Fin n))) (alive : Finset (challenge n))
    (debt : ∑ x, r x = d) (lo : ∀ x, r x ≤ 12) (bank : R.card + d * b ≤ L)
    (bound : ∀ I : Finset (Fin n), (∀ x ∈ I, 0 < r x) → 0 < I.card → I.card ≤ t →
      danger star R (feeFor b r) I ≤ I.card * ceilingAt C b t I.card)
    (valid : alive ⊆ problems n k) (cover : ∀ i ∈ problems n k, live i M → i ∈ alive)
    (pot : ∑ i ∈ alive, weight D i ^ (∑ x ∈ i.1, r x) < 1) :
    MakerCanForce (completeBoard n) b T M R := by
  classical
  induction d generalizing r M R alive with
  | zero =>
    have hz (x : Fin n) : r x = 0 := by
      have h := Finset.single_le_sum (f := r) (fun y _ => Nat.zero_le (r y)) (Finset.mem_univ x)
      omega
    have empty := no_survivor _ _ _ pot (fun i _ => by simp [hz])
    apply finish M R (expansion_of_no_pair M room ?_) (by omega)
    intro S U hs hsk hu _
    have hi : (S, U) ∈ problems n k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hsk, hu⟩
    by_contra hn
    have h := cover _ hi hn
    simp [empty] at h
  | succ d ih =>
    let active := Finset.univ.filter fun x => 0 < r x
    have pos : active.Nonempty := by
      by_contra H
      have hz (x : Fin n) : r x = 0 := by
        by_contra h
        exact H ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero h⟩⟩
      simp [hz] at debt
    obtain ⟨v, hv, hmax⟩ := active.exists_max_image (score star R (feeFor b r)) pos
    have hv' : 0 < r v := (Finset.mem_filter.mp hv).2
    have old (I : Finset (Fin n)) (sub : I ⊆ active) :=
      bound I (fun x hx => (Finset.mem_filter.mp (sub hx)).2)
    have br := danger_readout star R (feeFor b r) active C b ht old hv
    have hf : feeFor b r v ≤ 12 * b := by
      unfold feeFor
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      linarith [Nat.cast_nonneg (α := ℝ) (r v)]
    let E := choices v R
    have hc : (n : ℝ) ≤ E.card + ((star v ∩ R).card : ℝ) + 1 := by
      exact_mod_cast enough_choices v R
    have hE : D ≤ (E.card : ℝ) := by linarith
    have hpos : E.Nonempty := Finset.card_pos.mp (by exact_mod_cast lt_of_lt_of_le hD hE)
    obtain ⟨u, hu, step⟩ := endpoint_choice v E hpos alive Prod.fst (fun i => i.1 ∪ i.2)
      (weight D) (fun i => ∑ x ∈ i.1, r x) (fun i _ => by unfold weight; positivity)
      (fun i hi => weight_bound hD E hE (valid hi)) (fun i _ hvi => hv'.trans_le
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hvi))
    let e := s(v, u)
    have hvu : v ≠ u := (Finset.ne_of_mem_erase (Finset.mem_filter.mp hu).1).symm
    have hR : e ∉ R := (Finset.mem_filter.mp hu).2
    let r' := leftAfter r v
    let alive' := alive.filter (fun i => v ∉ i.1 ∨ u ∈ i.1 ∪ i.2)
    have newPot : ∑ i ∈ alive', weight D i ^ (∑ x ∈ i.1, r' x) < 1 := by
      apply lt_of_le_of_lt _ pot
      apply le_trans _ step
      apply Finset.sum_le_sum
      intro i _
      have h := payment r v hv' i.1
      have hr : (∑ x ∈ i.1, r' x) = if v ∈ i.1 then (∑ x ∈ i.1, r x) - 1
          else ∑ x ∈ i.1, r x := by
        change (∑ x ∈ i.1, leftAfter r v x) = _
        split <;> rename_i hvi <;> simp [hvi] at h <;> omega
      rw [hr]
    have after (A : Finset (Sym2 (Fin n))) (ha : A.card ≤ b) :
        MakerCanForce (completeBoard n) b T (insert e M) (R ∪ A) := by
      have hcard := Finset.card_union_le R A
      have bank' : (R ∪ A).card + d * b ≤ L := by rw [Nat.succ_mul d b] at bank; omega
      have hr' (x : Fin n) : r' x ≤ r x := by simp [r', leftAfter]; split <;> omega
      apply ih r' (insert e M) (R ∪ A) alive' ?_ (fun x => (hr' x).trans (lo x)) bank' ?_
        (fun _ h => valid (Finset.mem_filter.mp h).1) ?_ newPot
      · have h := payment r v hv' Finset.univ
        simp only [Finset.mem_univ, ↓reduceIte] at h
        change (∑ x, leftAfter r v x) = d
        omega
      · intro I hI hi hik
        rw [show feeFor b r' = _ from pay_fee b r v hv']
        apply danger_bound_round star R A (feeFor b r) v active C b t hv ?_
          (Nat.cast_nonneg _) (by exact_mod_cast ha) ?_ hmax (fun i h => stars_linear i v h) old I
          (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hI x hx).trans_le (hr' x)⟩) hi hik
        · intro i
          apply mul_nonneg _ (Nat.cast_nonneg _)
          exact sub_nonneg.mpr (by exact_mod_cast lo i)
        · exact le_trans (by exact_mod_cast (show (R ∪ A).card ≤ L by omega)) cap
      · intro i hvalid hlive
        apply Finset.mem_filter.mpr
        refine ⟨cover _ hvalid (fun h => ?_), ?_⟩
        · obtain ⟨x, hx, y, hy, hxy⟩ := h
          exact hlive ⟨x, hx, y, hy, arena_mono (Finset.subset_insert _ _) hxy⟩
        · by_contra! h
          exact hlive ⟨v, h.1, u, h.2, Finset.mem_insert_self e M, hvu⟩
    -- A choice already owned by Maker pays the virtual debt without spending a game move.
    -- Otherwise spend a real move and maintain the invariant against every legal response.
    by_cases owned : e ∈ M
    · simpa only [Finset.insert_eq_of_mem owned, Finset.union_empty] using after ∅ (by simp)
    · refine .move M R e (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (pair_star hvu)).1,
        fun h => (Finset.mem_union.mp h).elim owned hR⟩) fun A _ hA => ?_
      exact after A (hA.trans_le (min_le_left _ _))


private theorem initial_potential {n k : ℕ} {D : ℝ} (hD : 0 < D) (room : 3 * k ≤ n)
    (small : ∀ s : ℕ, 0 < s → s ≤ k →
      (Real.exp 1 / s * n) ^ 3 * (3 * s / D) ^ 12 ≤ 1 / 4) :
    ∑ i ∈ problems n k, weight D i ^ (∑ _x ∈ i.1, 12) < 1 := by
  classical
  let F (j : ℕ) : Finset (challenge n) :=
    Finset.univ.powersetCard (j + 1) ×ˢ Finset.univ.powersetCard (2 * (j + 1))
  have memF (i : challenge n) (j : ℕ) : i ∈ F j ↔
      i.1.card = j + 1 ∧ i.2.card = 2 * (j + 1) := by simp [F]
  have decomp : problems n k = (Finset.range k).biUnion F := by
    ext i
    constructor
    · intro hi
      obtain ⟨hp, hk, h2⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_biUnion.mpr ⟨i.1.card - 1, Finset.mem_range.mpr (by omega),
        (memF ..).mpr ⟨by omega, by omega⟩⟩
    · intro hi
      obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.mp hi
      obtain ⟨h1, h2⟩ := (memF ..).mp h
      have := Finset.mem_range.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega, by omega⟩
  rw [decomp, Finset.sum_biUnion (by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro i ha hb
    have h1 := ((memF i a).mp ha).1
    have h2 := ((memF i b).mp hb).1
    omega)]
  apply lt_of_le_of_lt (Finset.sum_le_sum ?_) (geometric_budget k)
  intro j hj
  let s := j + 1
  have hp : 0 < s := Nat.zero_lt_succ _
  have hk : s ≤ k := Finset.mem_range.mp hj
  have hc : (F j).card = n.choose s * n.choose (2*s) := by simp [F, s]
  calc
    _ = ∑ _i ∈ F j, (3 * (s : ℝ) / D) ^ (12 * s) := Finset.sum_congr rfl fun i hi => by
      have h1 : i.1.card = s := ((memF i j).mp hi).1
      simp [weight, h1, Nat.mul_comm]
    _ = (n.choose s : ℝ) * n.choose (2 * s) * (3 * (s : ℝ) / D) ^ (12 * s) := by
      rw [Finset.sum_const, nsmul_eq_mul, hc, Nat.cast_mul]
    _ ≤ _ := mass_at_size hp (by omega) (by positivity) (small s hp hk)

private theorem finite_expander {n k b t L : ℕ} {C D : ℝ} (ht : 0 < t) (hD : 0 < D)
    (cap : (L : ℝ) ≤ t * C) (bank : (12 * n + 1) * b ≤ L) (start : (b : ℝ) ≤ C)
    (space : D + 1 + 12 * b + C + (t - 1 : ℝ) + b * (harmonic (t - 1) : ℝ) ≤ n)
    (room : 3 * k ≤ n) (small : ∀ s : ℕ, 0 < s → s ≤ k →
      (Real.exp 1 / s * n) ^ 3 * (3 * s / D) ^ 12 ≤ 1 / 4)
    {T : Finset (Sym2 (Fin n)) → Prop}
    (finish : ∀ M R, expands M k → R.card ≤ L → MakerCanForce (completeBoard n) b T M R) :
    MakerWinsBreakerFirst (completeBoard n) b T := by
  classical
  intro first _ hc
  have hfirst := hc.trans_le (min_le_left _ _)
  apply expand_play ht hD cap space room finish (12 * n) (fun _ => 12) ∅ first (problems n k)
    (by simp [Nat.mul_comm]) (by simp) (by rw [Nat.add_mul, one_mul] at bank; omega) ?_
    (fun _ h => h) (fun _ hi _ => hi) (initial_potential hD room small)
  intro I _ hi hik
  have fee : feeFor b (fun _ : Fin n => 12) = fun _ => 0 := by funext i; simp [feeFor]
  rw [fee]
  exact
    danger_start star first C b t (Nat.cast_nonneg _) (le_trans (by exact_mod_cast hfirst) start) I
      hi hik


private theorem mass_scaling {a c N S : ℝ} (ha : 0 < a) (hn : 0 < N) (hs : 0 < S)
    (hsc : S ≤ c * N) (hc : c ≤ 1) (tiny : (Real.exp 1) ^ 3 * (3 / a) ^ 12 * c ≤ 1 / 4) :
    (Real.exp 1 / S * N) ^ 3 * (3 * S / (a * N)) ^ 12 ≤ 1 / 4 := by
  let x := S / N
  have hx : 0 ≤ x := (div_pos hs hn).le
  have hxc : x ≤ c := (div_le_iff₀ hn).mpr hsc
  have hx1 := hxc.trans hc
  have hp : x ^ 9 ≤ x := by
    simpa only [pow_one] using pow_le_pow_of_le_one hx hx1 (show 1 ≤ 9 by decide)
  calc
    _ = ((Real.exp 1) ^ 3 * (3 / a) ^ 12) * x ^ 9 := by dsimp [x]; field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hp.trans hxc) (by positivity)).trans tiny

private theorem small_bias {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop,
    ∀ b : ℕ, (b : ℝ) * Real.log n ≤ n → (b : ℝ) ≤ δ * n := by
  have H := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (1 / δ)
  filter_upwards [H] with n hn
  intro b hb
  change 1 / δ ≤ Real.log n at hn
  calc
    (b : ℝ) = δ * (b * (1 / δ)) := by field_simp
    _ ≤ δ * (b * Real.log n) := by gcongr
    _ ≤ δ * n := by gcongr

private theorem endgame {n k b L : ℕ} (v : Fin n) (budget : 2 * (L + (2 * n + 1) * b) < k * k)
    (count : ∀ M : Finset (Sym2 (Fin n)), expands M k → component M v = Finset.univ →
      ¬ HamiltonianTarget n M → k * k ≤ 2 * (boosters M).card)
    (M R : Finset (Sym2 (Fin n))) (exp : expands M k) (hR : R.card ≤ L) :
    MakerCanForce (completeBoard n) b (HamiltonianTarget n) M R := by
  have eq : (2 * n + 1) * b = n * b + (n + 1) * b := by ring
  rw [eq] at budget
  apply connect_stage v n M R exp (Nat.sub_le ..) (by omega)
  intro M' R' hm hr bank
  exact booster_stage v count (n + 1) _ _ hm hr (Nat.sub_le ..) (by omega)

private theorem maker_parameters (ε : ℝ) (he : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ b : ℕ, (b : ℝ) ≤ (1 - ε) * n / Real.log n →
    ∃ (k t L : ℕ) (C D : ℝ), 0 < k ∧ 0 < t ∧ 0 < D ∧ (L : ℝ) ≤ t * C ∧
      (12 * n + 1) * b ≤ L ∧ (b : ℝ) ≤ C ∧
      D + 1 + 12 * b + C + (t - 1 : ℝ) + b * (harmonic (t - 1) : ℝ) ≤ n ∧
      3 * k ≤ n ∧ (∀ s : ℕ, 0 < s → s ≤ k →
        (Real.exp 1 / s * n) ^ 3 * (3 * s / D) ^ 12 ≤ 1 / 4) ∧
      2 * (L + (2 * n + 1) * b) < k * k := by
  let a := min ε 1 / 16
  have ha : 0 < a := div_pos (lt_min he zero_lt_one) (by norm_num)
  have ha1 : a ≤ 1 := by dsimp [a]; linarith [min_le_right ε 1]
  have hae : 16 * a ≤ ε := by dsimp [a]; linarith [min_le_left ε 1]
  let P := (Real.exp 1) ^ 3 * (3 / a) ^ 12
  have hP : 0 < P := by dsimp [P]; positivity
  let c := min (1 / 4 : ℝ) (1 / (4 * P))
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc4 : c ≤ 1 / 4 := min_le_left ..
  have tiny : P * c ≤ 1 / 4 := calc
    _ ≤ P * (1 / (4 * P)) := mul_le_mul_of_nonneg_left (min_le_right ..) hP.le
    _ = _ := by field_simp
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hcast.eventually_ge_atTop (2 / a), hcast.eventually_ge_atTop (2 / c),
    eventually_ge_atTop 3, (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1,
    small_bias (show 0 < a / 13 by positivity), small_bias (show 0 < a ^ 2 / 26 by positivity),
    small_bias (show 0 < c ^ 2 / 256 by positivity)] with n na nc hn hl ba ba2 bc2
  intro b hb
  change 2 / a ≤ (n : ℝ) at na
  change 2 / c ≤ (n : ℝ) at nc
  change 1 ≤ Real.log n at hl
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have np : (0 : ℝ) < n := by linarith
  have haN := (div_le_iff₀ ha).mp na
  have hcN := (div_le_iff₀ hc).mp nc
  have hbL := (le_div_iff₀ (by linarith : 0 < Real.log n)).mp hb
  have hbN : (b : ℝ) * Real.log n ≤ n := by nlinarith [mul_nonneg he.le np.le]
  specialize ba b hbN
  specialize ba2 b hbN
  specialize bc2 b hbN
  let t := ⌊a * n⌋₊
  let k := ⌊c * n⌋₊
  let L := (12 * n + 1) * b
  have tlo := Nat.lt_floor_add_one (a * n)
  have klo := Nat.lt_floor_add_one (c * n)
  change a * n < (t : ℝ) + 1 at tlo
  change c * n < (k : ℝ) + 1 at klo
  have tup : (t : ℝ) ≤ a * n := Nat.floor_le (by positivity)
  have kup : (k : ℝ) ≤ c * n := Nat.floor_le (by positivity)
  have tpos : 0 < t := Nat.floor_pos.mpr (by linarith)
  have kpos : 0 < k := Nat.floor_pos.mpr (by linarith)
  have bigt : a * n / 2 ≤ t := by linarith
  have bigk : c * n / 2 ≤ k := by linarith
  have hL : (L : ℝ) ≤ 13 * n * b := by
    dsimp [L]
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  refine ⟨k, t, L, a * n, a * n, kpos, tpos, mul_pos ha np, ?_, le_rfl, by linarith, ?_, ?_, ?_, ?_⟩
  · apply hL.trans
    nlinarith only [mul_le_mul_of_nonneg_right bigt (mul_pos ha np).le,
      mul_le_mul_of_nonneg_right ba2 np.le]
  · have htn : (t : ℝ) ≤ n := tup.trans (by nlinarith [mul_le_mul_of_nonneg_right ha1 np.le])
    have tN : t ≤ n := by exact_mod_cast htn
    have hh : (harmonic (t - 1) : ℝ) ≤ 1 + Real.log n := by
      by_cases hz : t - 1 = 0
      · simp [hz]; linarith
      have hp : 0 < (t - 1 : ℕ) := Nat.pos_of_ne_zero hz
      have hlog := Real.log_le_log (by exact_mod_cast hp : 0 < ((t - 1 : ℕ) : ℝ))
        (show ((t - 1 : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : t - 1 ≤ n))
      linarith [harmonic_le_one_add_log (t - 1)]
    nlinarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg b : (0 : ℝ) ≤ b),
      hbL, tup, ba, mul_le_mul_of_nonneg_right hae np.le, mul_nonneg ha.le np.le]
  · exact_mod_cast (show 3 * (k : ℝ) ≤ n by
      nlinarith only [kup, mul_le_mul_of_nonneg_right hc4 np.le, np.le])
  · intro s hs hsk
    exact mass_scaling ha np (by exact_mod_cast hs) (le_trans (by exact_mod_cast hsk) kup)
      (by linarith : c ≤ 1) tiny
  · have hk2 := mul_self_le_mul_self (show 0 ≤ c * n / 2 by positivity) bigk
    have bbn := mul_le_mul_of_nonneg_right bc2 np.le
    have bbn' := mul_le_mul_of_nonneg_left n1 (Nat.cast_nonneg b : 0 ≤ (b : ℝ))
    have pos := mul_pos (pow_pos hc 2) (pow_pos np 2)
    dsimp [L]
    apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    nlinarith only [hk2, bbn, bbn', pos]


private def links {V : Type*} [DecidableEq V] : List V → Finset (Sym2 V)
  | [] => ∅
  | a :: t => (t.head?.toList.map (fun b => s(a, b))).toFinset ∪ links t

private theorem links_append {V : Type*} [DecidableEq V] (p q : List V) :
    links (p ++ q) = links p ∪ links q ∪
      ((p.getLast?.toList ×ˢ q.head?.toList).map (fun ab => s(ab.1, ab.2))).toFinset := by
  induction p with
  | nil => simp [links]
  | cons a l ih =>
    cases l with
    | nil => cases q <;> simp [links, Finset.union_comm]
    | cons b l =>
      change ({s(a,b)} ∪ links ((b::l) ++ q)) =
        ({s(a,b)} ∪ links (b::l)) ∪ links q ∪ _
      rw [ih]
      simp only [Finset.union_assoc, List.getLast?_cons_cons]

private theorem links_reverse {V : Type*} [DecidableEq V] (p : List V) :
    links p.reverse = links p := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, links_append, ih]
    cases l with
    | nil => simp [links]
    | cons b l => simp [links, Sym2.eq_swap (a := b) (b := a), Finset.union_comm]

private theorem links_join {V : Type*} [DecidableEq V] (p : List V) (hp : p ≠ []) (y : V)
    (t : List V) : links (p ++ y :: t) = links p ∪ links (y :: t) ∪ {s(p.getLast hp, y)} := by
  rw [links_append]
  simp [List.getLast?_eq_some_getLast hp]

private theorem chain_links {V : Type*} [DecidableEq V] (G : SimpleGraph V) (l : List V) :
    l.IsChain G.Adj ↔ ∀ e ∈ links l, e ∈ G.edgeSet := by
  induction l with
  | nil => simp [links]
  | cons a t ih =>
    cases t with
    | nil => simp [links]
    | cons b t => simp [links, ih, List.isChain_cons_cons]

-- Reverse a nonempty prefix across a chord. This changes the free endpoint, not the fixed end.
private inductive rotated {V : Type*} (G : SimpleGraph V) (p : List V) : List V → Prop where
  | original : rotated G p p
  | step (u : List V) (y : V) (t : List V) (hu : u ≠ [])
      (prev : rotated G p (u ++ y :: t)) (edge : G.Adj (u.head hu) y) :
      rotated G p (u.reverse ++ y :: t)

private theorem rotated_perm {V : Type*} {G : SimpleGraph V} {p q : List V} (h : rotated G p q) :
    q.Perm p := by
  induction h with
  | original => rfl
  | step u y t _ _ _ ih => exact (u.reverse_perm.append_right _).trans ih

private theorem rotated_last {V : Type*} {G : SimpleGraph V} {p q : List V} (h : rotated G p q) :
    q.getLast? = p.getLast? := by
  induction h with
  | original => rfl
  | step u y t hu _ _ ih =>
    have ht := List.getLast?_eq_some_getLast (List.cons_ne_nil y t)
    simpa [List.getLast?_append, ht] using ih

private theorem rotated_chain {V : Type*} {G : SimpleGraph V} {p q : List V}
    (h : rotated G p q) (hp : p.IsChain G.Adj) : q.IsChain G.Adj := by
  classical
  induction h with
  | original => exact hp
  | step u y t hu _ edge ih =>
    rw [chain_links, links_join _ (by simpa using hu), links_reverse]
    rw [chain_links, links_join _ hu] at ih
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact ih e (Finset.mem_union_left _ h)
    · rw [Finset.mem_singleton.mp h]
      simpa using edge

private noncomputable def ends {V : Type*} [Fintype V] (G : SimpleGraph V) (p : List V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun x => ∃ q : List V, rotated G p (x :: q)

private theorem head_end {V : Type*} [Fintype V] {G : SimpleGraph V} {p q : List V}
    (h : rotated G p q) (hq : q ≠ []) : q.head hq ∈ ends G p := by
  classical
  cases q with
  | nil => contradiction
  | cons x t => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, h⟩

-- Away from the endpoints and their original path-neighbors, rotations create no new links.
private theorem pivot_invariant {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p q : List V} (h : rotated G p q) (z : V) (hz : z ∉ ends G p)
    (safe : ∀ w ∈ ends G p, s(z, w) ∉ links p) : ∀ a, s(z, a) ∈ links q → s(z, a) ∈ links p := by
  induction h with
  | original => exact fun _ h => h
  | step u y t hu prev edge ih =>
    have hu' : u.reverse ≠ [] := by simpa using hu
    have next := rotated.step u y t hu prev edge
    have he : u.head hu ∈ ends G p := by simpa [hu] using head_end prev (by simp)
    have he' : u.getLast hu ∈ ends G p := by simpa [hu, hu'] using head_end next (by simp)
    intro a hza
    rw [links_join _ hu', links_reverse] at hza
    rcases Finset.mem_union.mp hza with h | h
    · apply ih a
      rw [links_join _ hu]
      exact Finset.mem_union_left _ h
    · have eq : s(z, a) = s(u.head hu, y) := by simpa using Finset.mem_singleton.mp h
      rcases Sym2.eq_iff.mp eq with h | h
      · exact (hz (h.1 ▸ he)).elim
      · have hz' := h.1
        subst y
        apply False.elim (safe _ he' (ih _ ?_))
        rw [links_join _ hu, Sym2.eq_swap (a := z) (b := u.getLast hu)]
        exact Finset.mem_union_right _ (Finset.mem_singleton_self _)


private theorem vertices_of_link {V : Type*} [DecidableEq V] (p : List V) {x y : V}
    (h : s(x, y) ∈ links p) : x ∈ p ∧ y ∈ p := by
  induction p with
  | nil => simp [links] at h
  | cons a t ih =>
    cases t with
    | nil => simp [links] at h
    | cons b t =>
      change s(x, y) ∈ ({s(a, b)} : Finset (Sym2 V)) ∪ links (b :: t) at h
      rcases Finset.mem_union.mp h with h | h
      · have eq : s(x, y) = s(a, b) := by simpa using h
        rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · obtain ⟨hx, hy⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy⟩

private def near {V : Type*} [Fintype V] [DecidableEq V] (p : List V) (x : V) : Finset V :=
  Finset.univ.filter fun y => s(x, y) ∈ links p

private theorem near_small {V : Type*} [Fintype V] [DecidableEq V] (p : List V) (x : V)
    (hn : p.Nodup) : (near p x).card ≤ if p.head? = some x then 1 else 2 := by
  induction p with
  | nil => simp [near, links]
  | cons a t ih =>
    cases t with
    | nil => simp [near, links]
    | cons b t =>
      have hna := (List.nodup_cons.mp hn).1
      have ht := ih (List.nodup_cons.mp hn).2
      have decomp {y : V} (hy : y ∈ near (a :: b :: t) x) :
          (x = a ∧ y = b ∨ x = b ∧ y = a) ∨ y ∈ near (b :: t) x := by
        rcases Finset.mem_union.mp (Finset.mem_filter.mp hy).2 with h | h
        · exact Or.inl (Sym2.eq_iff.mp (by simpa using h))
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      by_cases hxa : a = x
      · subst x
        simp only [List.head?_cons, ↓reduceIte]
        have sub : near (a :: b :: t) a ⊆ {b} := by
          intro y hy
          rcases decomp hy with (h | h) | h
          · exact Finset.mem_singleton.mpr h.2
          · exact (hna (List.mem_cons.mpr (Or.inl h.1))).elim
          · exact (hna (vertices_of_link _ (Finset.mem_filter.mp h).2).1).elim
        exact (Finset.card_le_card sub).trans_eq (Finset.card_singleton _)
      · simp only [List.head?_cons, Option.some.injEq, hxa, ↓reduceIte]
        by_cases hxb : b = x
        · subst x
          simp only [List.head?_cons, ↓reduceIte] at ht
          have sub : near (a :: b :: t) b ⊆ insert a (near (b :: t) b) := by
            intro y hy
            rcases decomp hy with (h | h) | h
            · exact (hxa h.1.symm).elim
            · exact Finset.mem_insert.mpr (Or.inl h.2)
            · exact Finset.mem_insert.mpr (Or.inr h)
          have := (Finset.card_le_card sub).trans (Finset.card_insert_le ..)
          omega
        · have sub : near (a :: b :: t) x ⊆ near (b :: t) x := by
            intro y hy
            rcases decomp hy with (h | h) | h
            · exact (hxa h.1.symm).elim
            · exact (hxb h.1.symm).elim
            · exact h
          exact (Finset.card_le_card sub).trans (by simpa [hxb] using ht)

private theorem below_height {n : ℕ} {M : Finset (Sym2 (Fin n))} (p : List (Fin n))
    (hn : p.Nodup) (hc : p.IsChain (arena M).Adj) : p.length ≤ pathHeight M := by
  classical
  have le : p.length ≤ n := by
    have h := Finset.card_le_univ p.toFinset
    simpa [List.toFinset_card_of_nodup hn] using h
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    p, rfl, hn, hc⟩)

private theorem posa_ends {n k : ℕ} {M : Finset (Sym2 (Fin n))} (exp : expands M k)
    (p : List (Fin n)) (ne : p ≠ []) (hn : p.Nodup) (hc : p.IsChain (arena M).Adj)
    (maximal : p.length = pathHeight M) : k < (ends (arena M) p).card := by
  classical
  let X := ends (arena M) p
  have base : p.head ne ∈ X := head_end .original ne
  have lower := Finset.card_pos.mpr ⟨_, base⟩
  by_contra! small
  have big := exp X lower small
  have sub : outside M X ⊆ X.biUnion (near p) := by
    intro z hz
    obtain ⟨hz, x, hx, xz⟩ := Finset.mem_filter.mp hz
    have hout := (Finset.mem_sdiff.mp hz).2
    by_contra bad
    have safe (w : Fin n) (hw : w ∈ X) : s(z, w) ∉ links p := by
      intro h
      exact bad (Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Sym2.eq_swap (a := w) (b := z)) ▸ h⟩⟩)
    obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hx).2
    have perm := rotated_perm ht
    have simple := perm.nodup_iff.mpr hn
    have chain := rotated_chain ht hc
    have hlen := perm.length_eq.trans maximal
    have inside : z ∈ x :: t := by
      by_contra h
      have more := below_height (M := M) (z :: x :: t) (List.nodup_cons.mpr ⟨h, simple⟩)
        (List.isChain_cons_cons.mpr ⟨xz.symm, chain⟩)
      simp only [List.length_cons] at more hlen
      omega
    obtain ⟨u, v, eq⟩ := List.append_of_mem inside
    have hu : u ≠ [] := by
      rintro rfl
      simp only [List.nil_append, List.cons.injEq] at eq
      exact hout (eq.1 ▸ hx)
    have orig : rotated (arena M) p (u ++ z :: v) := eq ▸ ht
    have hhead : u.head hu = x := by
      have hh := congrArg List.head? eq
      simpa [hu, List.head?_eq_some_head hu] using hh.symm
    have next := rotated.step u z v hu orig (hhead ▸ xz)
    have wend : u.getLast hu ∈ X := by
      simpa [hu] using head_end next (by simp)
    apply safe _ wend (pivot_invariant orig z hout safe _ ?_)
    rw [links_join _ hu, Sym2.eq_swap (a := z) (b := u.getLast hu)]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  -- The original free endpoint contributes at most one path-neighbor, making the bound strict.
  have hsum : (∑ w ∈ X, (near p w).card) < ∑ _w ∈ X, 2 := by
    apply Finset.sum_lt_sum (fun w _ => (near_small p w hn).trans (by split <;> decide))
    refine ⟨p.head ne, base, ?_⟩
    have h := near_small p (p.head ne) hn
    simp only [List.head?_eq_some_head ne, ↓reduceIte] at h
    omega
  have := ((Finset.card_le_card sub).trans Finset.card_biUnion_le).trans_lt hsum
  rw [Finset.sum_const, smul_eq_mul] at this
  omega


private theorem longest {n : ℕ} (M : Finset (Sym2 (Fin n))) : ∃ p : List (Fin n),
    p.length = pathHeight M ∧ p.Nodup ∧ p.IsChain (arena M).Adj := by
  classical
  let H := (Finset.range (n+1)).filter fun t => ∃ p : List (Fin n),
    p.length = t ∧ p.Nodup ∧ p.IsChain (arena M).Adj
  have h0 : 0 ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), [], rfl, by simp⟩
  obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_sup H ⟨0,h0⟩ id
  obtain ⟨p, hp, hn, hc⟩ := (Finset.mem_filter.mp hj).2
  exact ⟨p, hp.trans heq.symm, hn, hc⟩

private theorem path_three {n k : ℕ} {M : Finset (Sym2 (Fin n))} (v : Fin n) (hk : 0 < k)
    (exp : expands M k) : 3 ≤ pathHeight M := by
  classical
  have H := exp {v} (by simp) (by rw [Finset.card_singleton]; omega)
  have H' : 1 < (outside M {v}).card := by rw [Finset.card_singleton] at H; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp H'
  have getadj (z : Fin n) (hz : z ∈ outside M {v}) : (arena M).Adj v z := by
    obtain ⟨_, w, hw, h⟩ := Finset.mem_filter.mp hz
    simpa only [arena, Finset.mem_singleton.mp hw] using h
  have vx := getadj x hx
  have vy := getadj y hy
  exact below_height [x, v, y] (by simp [vx.ne.symm, hxy, vy.ne])
    (by simpa using And.intro vx.symm vy)

private theorem crossing_of_walk {V : Type*} {G : SimpleGraph V} (S : Set V) {a b : V}
    (walk : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) : ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  induction walk with
  | nil => exact (hb ha).elim
  | @cons a z b e w ih =>
    by_cases hz : z ∈ S
    · exact ih hz hb
    · exact ⟨a, ha, z, hz, e⟩

private theorem cycle_or_extend {n : ℕ} {M : Finset (Sym2 (Fin n))} (root : Fin n)
    (conn : component M root = Finset.univ) (p : List (Fin n)) (ne : p ≠ [])
    (hn : p.Nodup) (hc : p.IsChain (arena M).Adj) (three : 3 ≤ p.length)
    (close : (arena M).Adj (p.getLast ne) (p.head ne)) :
    HamiltonianTarget n M ∨ p.length < pathHeight M := by
  classical
  by_cases span : ∀ v : Fin n, v ∈ p
  · left
    let w := p.getLast ne
    apply SimpleGraph.IsHamiltonian.of_cyclic_list (arena M) (w :: p) (by simp)
    · simp [w, ne]
    · exact List.isChain_cons.mpr ⟨by simpa [List.head?_eq_some_head ne] using close, hc⟩
    · exact hn
    · exact span
    · simpa using three
  · right
    push Not at span
    obtain ⟨v, hv⟩ := span
    have reach (z : Fin n) : (arena M).Reachable root z :=
      mem_component.mp (conn ▸ Finset.mem_univ _)
    obtain ⟨w⟩ := (reach (p.head ne)).symm.trans (reach v)
    obtain ⟨x, hx, y, hy, hxy⟩ := crossing_of_walk {z | z ∈ p} w (List.head_mem ne) hv
    obtain ⟨l, r, eq⟩ := List.append_of_mem hx
    subst p
    let q := (x :: r) ++ l
    have perm : q.Perm (l ++ x :: r) := List.perm_append_comm
    have hq : q.IsChain (arena M).Adj := by
      obtain ⟨hl, hr, _⟩ := List.isChain_append.mp hc
      apply List.isChain_append.mpr ⟨hr, hl, ?_⟩
      cases l with
      | nil => simp
      | cons z t =>
        simpa [List.getLast?_eq_some_getLast (List.cons_ne_nil x r),
          List.getLast_append, List.head_append] using close
    have hpath := below_height (M := M) (y :: q)
      (List.nodup_cons.mpr ⟨fun h => hy (perm.mem_iff.mp h), perm.nodup_iff.mpr hn⟩)
      (List.isChain_cons.mpr ⟨by simpa [q] using hxy.symm, hq⟩)
    rw [List.length_cons, perm.length_eq] at hpath
    omega


private theorem booster_of_path {n : ℕ} {M : Finset (Sym2 (Fin n))} (v : Fin n)
    (conn : component M v = Finset.univ) (notWon : ¬ HamiltonianTarget n M) (x y : Fin n)
    (p : List (Fin n)) (he : p.head? = some y) (hl : p.getLast? = some x)
    (hn : p.Nodup) (hc : p.IsChain (arena M).Adj)
    (maximal : p.length = pathHeight M) (three : 3 ≤ p.length) : s(x, y) ∈ boosters M := by
  classical
  have ne : p ≠ [] := by rintro rfl; simp at he
  have head : p.head ne = y := by simpa [List.head?_eq_some_head ne] using he
  have last : p.getLast ne = x := by simpa [List.getLast?_eq_some_getLast ne] using hl
  have hxy : x ≠ y := by
    cases p with
    | nil => contradiction
    | cons z t =>
      have ht : t ≠ [] := by rintro rfl; simp at three
      have hh : z = y := by simpa using he
      have hx : t.getLast ht = x := by simpa [ht] using last
      exact fun eq => (List.nodup_cons.mp hn).1 (by rw [hh, ← eq, ← hx]; exact t.getLast_mem ht)
  have old : s(x, y) ∉ M := by
    intro hm
    have edge : (arena M).Adj x y := ⟨hm, hxy⟩
    have res := cycle_or_extend v conn p ne hn hc three (by simpa [head, last] using edge)
    exact res.elim notWon (by omega)
  let M' := insert s(x, y) M
  have sub : M ⊆ M' := Finset.subset_insert _ _
  have now : component M' v = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro z
    have h : z ∈ component M v := conn ▸ Finset.mem_univ _
    exact mem_component.mpr ((mem_component.mp h).mono (arena_mono sub))
  have edge : (arena M').Adj x y := ⟨Finset.mem_insert_self _ _, hxy⟩
  have res := cycle_or_extend v now p ne hn (hc.imp (fun _ _ h => arena_mono sub h)) three
    (by simpa [head, last] using edge)
  exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (pair_star hxy)).1, old⟩,
    by simpa [maximal] using res⟩

private theorem posa_boosters {n k : ℕ} (v : Fin n) (hk : 0 < k) (M : Finset (Sym2 (Fin n)))
    (exp : expands M k) (conn : component M v = Finset.univ) (notWon : ¬ HamiltonianTarget n M) :
    k * k ≤ 2 * (boosters M).card := by
  classical
  obtain ⟨p, hp, hn, hc⟩ := longest M
  have h3 := path_three v hk exp
  have ne : p ≠ [] := by rintro rfl; simp at hp; omega
  let X := ends (arena M) p
  have pick (x : Fin n) (hx : x ∈ X) := (Finset.mem_filter.mp hx).2
  choose f hf using pick
  -- Reverse a path to each first endpoint and rotate again, now fixing that endpoint.
  let q (x : Fin n) := if hx : x ∈ X then (x :: f x hx).reverse else []
  have specs (x : Fin n) (hx : x ∈ X) : (q x).getLast? = some x ∧ (q x).length = pathHeight M ∧
      (q x).Nodup ∧ (q x).IsChain (arena M).Adj := by
    have perm := rotated_perm (hf x hx)
    have chain := rotated_chain (hf x hx) hc
    simp only [q, dite_eq_left hx, List.getLast?_reverse, List.head?_cons, List.length_reverse,
      List.nodup_reverse, List.isChain_reverse, true_and]
    exact ⟨perm.length_eq.trans hp, perm.nodup_iff.mpr hn, chain.imp (fun _ _ h => h.symm)⟩
  apply booster_count_of_endpoints X (fun x => ends (arena M) (q x))
    (posa_ends exp p ne hn hc hp).le
  · intro x hx
    obtain ⟨hl, hm, hs, hc⟩ := specs x hx
    exact (posa_ends exp _ (fun H => by simp [H] at hl) hs hc hm).le
  · intro x hx y hy
    obtain ⟨hl, hm, hs, hc⟩ := specs x hx
    obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hy).2
    have perm := rotated_perm ht
    have hmax := perm.length_eq.trans hm
    exact booster_of_path v conn notWon x y (y :: t) rfl ((rotated_last ht).trans hl)
      (perm.nodup_iff.mpr hs) (rotated_chain ht hc) hmax (hmax.symm ▸ h3)

open Finset in
/-- **A bounded rank for Hamiltonicity.** For every positive integer $n$ there is a function
$r$ on sets of unordered pairs of vertices of $\{0,\ldots,n-1\}$, nondecreasing under inclusion
and taking integer values from $0$ to $2n+1$. For any such set $M$, let $G$ be the simple graph
whose edges are the pairs in $M$ with distinct endpoints. Suppose $G$ is not Hamiltonian
(the one-vertex graph counts as Hamiltonian). If $k$ is a positive integer and every set of
$s$ vertices with $1 \le s \le k$ has at least $2s$ neighbours outside that set, then at least
$k^2/2$ unordered pairs $e \notin M$ with distinct endpoints satisfy $r(M \cup \{e\}) > r(M)$. -/
public theorem exists_hamiltonian_rank {n : ℕ} (hn : 0 < n) :
    ∃ r : Finset (Sym2 (Fin n)) → ℕ, Monotone r ∧ (∀ M, r M ≤ 2 * n + 1) ∧
      ∀ (M : Finset (Sym2 (Fin n))) (k : ℕ), 0 < k → ¬ HamiltonianTarget n M →
        (∀ S : Finset (Fin n), 0 < S.card → S.card ≤ k → 2 * S.card ≤ (outside M S).card) →
        k * k ≤ 2 * ((completeBoard n \ M).filter fun e => r M < r (insert e M)).card := by
  -- Count the vertices in the component of `v` and on a longest path. Joining components
  -- increases the first term; after connectivity, Pósa boosters increase the second term or
  -- reach the top rank, reserved for Hamiltonian graphs.
  classical
  let v : Fin n := ⟨0, hn⟩
  let r (M : Finset (Sym2 (Fin n))) :=
    if HamiltonianTarget n M then 2 * n + 1 else (component M v).card + pathHeight M
  have cap (M : Finset (Sym2 (Fin n))) : (component M v).card + pathHeight M ≤ 2 * n := by
    have hc : (component M v).card ≤ n := by simpa using card_le_univ (component M v)
    have := pathHeight_le M
    omega
  have height {M N : Finset (Sym2 (Fin n))} (h : M ⊆ N) : pathHeight M ≤ pathHeight N := by
    obtain ⟨p, hp, hn, hc⟩ := longest M
    rw [← hp]
    exact below_height p hn (hc.imp fun _ _ hxy => arena_mono h hxy)
  have comp {M N : Finset (Sym2 (Fin n))} (h : M ⊆ N) :
      (component M v).card ≤ (component N v).card :=
    card_le_card fun _ hx => mem_component.mpr ((mem_component.mp hx).mono (arena_mono h))
  refine ⟨r, ?_, ?_, ?_⟩
  · intro M N h
    by_cases hm : HamiltonianTarget n M
    · simp [r, hm, hamiltonianTarget_mono n h hm]
    simp only [r, ite_eq_right hm]
    split
    · exact (cap M).trans (Nat.le_succ _)
    · exact Nat.add_le_add (comp h) (height h)
  · intro M
    unfold r
    split
    · exact le_rfl
    · exact (cap M).trans (Nat.le_succ _)
  intro M k hk hn hexp
  let A := (completeBoard n \ M).filter fun e => r M < r (insert e M)
  have grows (e : Sym2 (Fin n)) (he : e ∈ completeBoard n \ M)
      (h : HamiltonianTarget n (insert e M) ∨
        (component M v).card < (component (insert e M) v).card ∨
        pathHeight M < pathHeight (insert e M)) : e ∈ A := by
    apply mem_filter.mpr ⟨he, ?_⟩
    simp only [r, ite_eq_right hn]
    split
    · exact Nat.lt_succ_of_le (cap M)
    · have := comp (subset_insert e M)
      have := height (subset_insert e M)
      rcases h with ht | hc | hp
      · contradiction
      · omega
      · omega
  by_cases hc : component M v = univ
  · apply (posa_boosters v hk M hexp hc hn).trans (Nat.mul_le_mul_left 2 (card_le_card ?_))
    intro e he
    obtain ⟨he, hb⟩ := mem_filter.mp he
    exact grows e he (hb.imp_right Or.inr)
  · change k * k ≤ 2 * A.card
    by_contra! h
    obtain ⟨e, he, hg⟩ := connect_pick (R := A) v hexp (by omega) hc
    obtain ⟨hb, hf⟩ := mem_sdiff.mp he
    exact hf (mem_union_right _ (grows e
      (mem_sdiff.mpr ⟨hb, fun h => hf (mem_union_left _ h)⟩) (.inr (.inl hg))))

private theorem maker_asymptotic (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, 0 < b → (b : ℝ) ≤ (1 - ε) * n / Real.log n →
      MakerWinsBreakerFirst (completeBoard n) b (HamiltonianTarget n) := by
  filter_upwards [maker_parameters ε he, eventually_ge_atTop 1] with n params hn
  intro b _ hb
  obtain ⟨k, t, L, C, D, hk, ht, hD, cap, bank, start, space, room, small, budget⟩ := params b hb
  let v : Fin n := ⟨0, hn⟩
  exact finite_expander ht hD cap bank start space room small
    (endgame v budget (posa_boosters v hk))


/--
**The critical bias of the Hamiltonicity game is $(1 + o(1))\, n / \ln n$.** Consider the
$(1 : b)$ Maker-Breaker game on the edges of the complete graph $K_n$ in which Breaker moves
first: Breaker claims $b$ free edges per turn (all remaining free edges if fewer than $b$ are
left), Maker claims one free edge per turn, and Maker wins if, once every edge is claimed, his
edges contain a Hamilton cycle. For every real $\varepsilon > 0$ there is $n_0$ such that for
every $n \ge n_0$, Maker has a winning strategy for every natural number $b$ with
$0 < b \le (1 - \varepsilon)\, n / \ln n$, and Maker has no winning strategy for any natural
number $b \ge (1 + \varepsilon)\, n / \ln n$.

Maker's side is Krivelevich's Theorem 1, which gives Maker a win for every
$b \le (1 - 30 / \ln^{1/4} n)\, n / \ln n$ once $n$ is large. Breaker's side follows from the
Chvátal-Erdős Theorem 3.1, whose Breaker strategy claims every edge at some vertex for every
$b > (1 + \varepsilon / 2)\, n / \ln n$ once $n$ is large.

Source: T. Szabó (joint with H.
Gebauer and M. Krivelevich), Thresholds for positional games, in Combinatorics, Oberwolfach Reports
5 (2008), no. 1, pp. 56-59, DOI 10.4171/OWR/2008/01; resolution: M. Krivelevich, The critical bias
for the Hamiltonicity game is (1 + o(1)) n / ln n, J. Amer. Math. Soc. 24 (2011), 125-131, DOI
10.1090/S0894-0347-2010-00678-9, arXiv:0909.2744; V. Chvátal and P. Erdős, Biased positional games,
Ann. Discrete Math. 2 (1978), 221-229, https://users.renyi.hu/~p_erdos/1978-06.pdf, Krivelevich,
Section 1 (Breaker moves first) and Theorem 1 (Maker wins for b ≤ (1 - 30/ln^{1/4} n) n/ln n);
Chvátal-Erdős, Section 1 (Breaker moves first) and Theorem 3.1 (Breaker wins T(n, b) for b > (1 + ε)
n/log n and n > n₀(ε), by isolating a vertex); report p. 57 (the Hamiltonicity game is harder for
Maker than the connectivity game), https://arxiv.org/abs/0909.2744.
-/
public theorem hamiltonicityCriticalBias_holds : hamiltonicityCriticalBias := by
  intro ε he
  exact (maker_asymptotic ε he).and (breaker_asymptotic ε he)

end MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted
