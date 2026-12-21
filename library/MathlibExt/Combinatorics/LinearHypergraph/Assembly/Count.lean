/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Family
import MathlibExt.Combinatorics.LinearHypergraph.Assembly.Coverage
import MathlibExt.Combinatorics.LinearHypergraph.Assembly.Claim

/-!
# Degrees of the uncoloured edges at vertices of $U$ (Step 9)

Step 9 of the proof of Theorem 1.1 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and
D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618
(arXiv:2101.04698), bounds the degree of each vertex in $H_{\mathrm{final}} = H \setminus
\bigcup_{c \in I} M_c$, where $I$ is the set of colours already used. Some matchings are
matchings of the multi-hypergraph $H_{\mathrm{reg}}$, which may cover a vertex $w$ by one of the
at most $n - 3 - d_H(w)$ singletons $\{w\}$ added at $w$; `cov c` is the vertex set covered
by the matching of colour $c$ counting such singletons, and $m(w)$ is the number of colours
whose matching misses $w$ in this sense.

## Main results

* `degree_sdiff_add_card_le`: (11.18)
  $d_{H_{\mathrm{final}}}(w) + |I| \le d_H(w) + m(w) + (n - 3 - d_H(w))$.
* `degree_bounds_of_coverage`: UC2, UC3 and UC4, from the coverage of $U$ by the matchings.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Finset V)}
  {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
/-- **(11.18).** Let $M_c \subseteq H$, $c \in I$, be pairwise edge-disjoint matchings with
$V(M_c) \subseteq \mathrm{cov}(c)$, such that at every vertex $w$ at most $n - 3 - d_H(w)$
colours $c$ have $w \in \mathrm{cov}(c) \setminus V(M_c)$. Then
$d_{H \setminus \bigcup_{c \in I} M_c}(w) + |I| \le d_H(w) +
|\{c \in I : w \notin \mathrm{cov}(c)\}| + (n - 3 - d_H(w))$. -/
private theorem degree_sdiff_add_card_le (I : Finset α) (M : α → Finset (Finset V))
    (cov : α → Finset V)
    (hsub : ∀ c ∈ I, M c ⊆ H) (hm : ∀ c ∈ I, IsMatchingFam id (M c))
    (hd : ∀ c ∈ I, ∀ d ∈ I, c ≠ d → Disjoint (M c) (M d))
    (hsing : ∀ w, (I.filter fun c => w ∈ cov c ∧ w ∉ covered id (M c)).card ≤
      Fintype.card V - 3 - degree H w) (w : V) :
    degree (H \ I.biUnion M) w + I.card ≤
      degree H w + (I.filter fun c => w ∉ cov c).card + (Fintype.card V - 3 - degree H w) := by
  classical
  have h1 := degree_sdiff_biUnion_add_card I M hsub hm hd w
  have h2 := Finset.card_filter_add_card_filter_not (s := I)
    (p := fun c => w ∈ covered id (M c))
  have h3 : (I.filter fun c => ¬ w ∈ covered id (M c)).card ≤
      (I.filter fun c => w ∉ cov c).card +
        (I.filter fun c => w ∈ cov c ∧ w ∉ covered id (M c)).card := by
    refine (Finset.card_le_card fun c hc => ?_).trans (Finset.card_union_le _ _)
    obtain ⟨hcI, hc⟩ := Finset.mem_filter.1 hc
    by_cases hw : w ∈ cov c
    · exact Finset.mem_union.2 (Or.inr (Finset.mem_filter.2 ⟨hcI, hw, hc⟩))
    · exact Finset.mem_union.2 (Or.inl (Finset.mem_filter.2 ⟨hcI, hw⟩))
  have h4 := hsing w
  omega

-- **UC2, UC3, UC4 (Step 9).** Let $H$ be linear with all edges of size at least two, and
-- let the colours used be $I = I_d \cup L$ (disjoint) with $|I_d| \le 1$, with matchings as in
-- `degree_sdiff_add_card_le`. Suppose that (D1) every $M_c$, $c \in I_d$, covers
-- $V^{(n-1)}(H)$, and every vertex of $V^{(n-2)}(H)$ it misses lies outside $S_1$; (NPC) every
-- $u \in U$ is missed by at most one $c \in L$, and the vertices of $U$ missed by any $c \in L$ lie
-- in $S_1$; and $V^{(n-2)}_+(H) \subseteq U$. Write $d_f$ for the degree in
-- $H \setminus \bigcup_{c \in I} M_c$. Then
-- * $d_f(w) + 1 + |I| \le n$ for $w \in U \setminus V^{(n-1)}(H)$;
-- * $d_f(w) + |I| \le n$ for $w \in V^{(n-1)}(H)$, and $d_f(w) + 1 + |I| \le n$ if moreover
--   every $c \in L$ covers $w$;
-- * at most $|L|$ vertices of $U$ are missed by some $c \in L$.
theorem degree_bounds_of_coverage (hH : IsLinear H) (h2 : ∀ e ∈ H, 2 ≤ e.card)
    (U S₁ : Finset V) (Id L : Finset α) (hdisj : Disjoint Id L) (hId1 : Id.card ≤ 1)
    (M : α → Finset (Finset V)) (cov : α → Finset V)
    (hsub : ∀ c ∈ Id ∪ L, M c ⊆ H) (hm : ∀ c ∈ Id ∪ L, IsMatchingFam id (M c))
    (hd : ∀ c ∈ Id ∪ L, ∀ d ∈ Id ∪ L, c ≠ d → Disjoint (M c) (M d))
    (hsing : ∀ w, ((Id ∪ L).filter fun c => w ∈ cov c ∧ w ∉ covered id (M c)).card ≤
      Fintype.card V - 3 - degree H w)
    (hId : ∀ c ∈ Id, degEq H (Fintype.card V - 1) ⊆ cov c)
    (hId2 : ∀ c ∈ Id, ∀ v, degree H v = Fintype.card V - 2 → v ∉ cov c → v ∉ S₁)
    (hL1 : ∀ u ∈ U, (L.filter fun c => u ∉ cov c).card ≤ 1)
    (hL2 : ∀ c ∈ L, (U \ cov c).card ≤ 1 ∧ U \ cov c ⊆ S₁)
    (hdegU : ∀ w, Fintype.card V - 2 ≤ degree H w → w ∈ U) :
    (∀ w ∈ U, degree H w ≠ Fintype.card V - 1 →
        degree (H \ (Id ∪ L).biUnion M) w + 1 + (Id ∪ L).card ≤ Fintype.card V) ∧
      (∀ w, degree H w = Fintype.card V - 1 →
        degree (H \ (Id ∪ L).biUnion M) w + (Id ∪ L).card ≤ Fintype.card V) ∧
      (∀ w, degree H w = Fintype.card V - 1 → (∀ c ∈ L, w ∈ cov c) →
        degree (H \ (Id ∪ L).biUnion M) w + 1 + (Id ∪ L).card ≤ Fintype.card V) ∧
      (univ.filter fun w => w ∈ U ∧ ∃ c ∈ L, w ∉ cov c).card ≤ L.card := by
  set n := Fintype.card V with hn
  have hbase := degree_sdiff_add_card_le (Id ∪ L) M cov hsub hm hd hsing
  have hsplit : ∀ w, ((Id ∪ L).filter fun c => w ∉ cov c).card =
      (Id.filter fun c => w ∉ cov c).card + (L.filter fun c => w ∉ cov c).card := by
    intro w
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hdisj)]
  have hdle : ∀ w, degree H w ≤ n - 1 := hH.degree_le_card_sub_one' h2
  have hIdle : ∀ w, (Id.filter fun c => w ∉ cov c).card ≤ 1 :=
    fun w => (Finset.card_filter_le _ _).trans hId1
  have hIdn1 : ∀ w, degree H w = n - 1 → (Id.filter fun c => w ∉ cov c).card = 0 := by
    intro w hw
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c hc hwc => hwc ?_)
    exact hId c hc (mem_degEq.2 hw)
  have hLzero : ∀ w, (∀ c ∈ L, w ∈ cov c) → (L.filter fun c => w ∉ cov c).card = 0 := by
    intro w hw
    exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c hc hwc => hwc (hw c hc))
  refine ⟨fun w hwU hne => ?_, fun w hw => ?_, fun w hw hL => ?_, ?_⟩
  · have h0 := hbase w
    have h1 := hsplit w
    have hdw := hdle w
    have hL := hL1 w hwU
    have hIdw := hIdle w
    by_cases hd2 : degree H w = n - 2
    · -- at most one colour misses `w`
      have hm1 : (Id.filter fun c => w ∉ cov c).card + (L.filter fun c => w ∉ cov c).card ≤ 1 := by
        by_cases hc : (Id.filter fun c => w ∉ cov c).card = 0
        · omega
        · obtain ⟨c, hcf⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hc)
          obtain ⟨hcI, hwc⟩ := Finset.mem_filter.1 hcf
          have hS := hId2 c hcI w hd2 hwc
          have : (L.filter fun c => w ∉ cov c).card = 0 := by
            refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun d hd hwd => hS ?_)
            exact (hL2 d hd).2 (Finset.mem_sdiff.2 ⟨hwU, hwd⟩)
          omega
      omega
    · omega
  · have hn1 : 0 < n := Fintype.card_pos_iff.2 ⟨w⟩
    have h0 := hbase w
    have h1 := hsplit w
    have hL := hL1 w (hdegU w (by omega))
    have h2' := hIdn1 w hw
    omega
  · have hn1 : 0 < n := Fintype.card_pos_iff.2 ⟨w⟩
    have h0 := hbase w
    have h1 := hsplit w
    have h2' := hIdn1 w hw
    have h3 := hLzero w hL
    omega
  · calc (univ.filter fun w => w ∈ U ∧ ∃ c ∈ L, w ∉ cov c).card ≤
          (L.biUnion fun c => U \ cov c).card := by
          refine Finset.card_le_card fun w hw => ?_
          obtain ⟨-, hwU, c, hc, hwc⟩ := Finset.mem_filter.1 hw
          exact Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_sdiff.2 ⟨hwU, hwc⟩⟩
      _ ≤ ∑ c ∈ L, (U \ cov c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ L, 1 := Finset.sum_le_sum fun c hc => (hL2 c hc).1
      _ = L.card := by simp

end MathlibExt.Combinatorics.LinearHypergraph
