/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.QuasirandomClassOne.ShanStatement
public import MathlibExt.Combinatorics.SimpleGraph.QuasirandomClassOne.Deficiency
public import MathlibExt.Combinatorics.SimpleGraph.QuasirandomClassOne.Matching
public import MathlibExt.Combinatorics.SimpleGraph.ClassOneCorollary
public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.ClassOne

/-!
# Optimal edge colourings of lower-regular graphs of even order

Theorem 9.5 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618 (arXiv:2101.04698), which is
Theorem 1.6 of S. Glock, D. Kühn and D. Osthus, *Optimal path and cycle decompositions of dense
quasirandom graphs*, J. Combin. Theory Ser. B 118 (2016), in the form of the remark below it.
It is derived here from the graph case of Theorem 3.3 of S. Shan, *Chromatic index of dense
quasirandom graphs*, J. Combin. Theory Ser. B 157 (2022), which is taken as a hypothesis.

Let $G$ be lower $(p, \varepsilon)$-regular on $n$ vertices, $n$ even, with deficiencies
$\mathrm{def}(v) = \Delta(G) - d_G(v) \le \nu n$ and $\mathrm{def}(w) \le \sum_{v \ne w}
\mathrm{def}(v)$ for a vertex $w$ of minimum degree. The deficiencies are realised by even vertex
sets $W_0, \dots, W_{k-1}$ (Hakimi's theorem and a greedy colouring), every vertex $v$ lying in
exactly $\mathrm{def}(v)$ of them. Removing a perfect matching of $G - W_j$ for each $j$ (Tutte's
theorem) leaves a $(\Delta(G) - k)$-regular lower-regular graph, which Shan's theorem colours
with $\Delta(G) - k$ colours; one more colour for each matching gives $\Delta(G)$ colours. This
replaces the linear forests of Glock, Kühn and Osthus, which need Hamilton paths, by perfect
matchings.

## Main results

* `sum_degree_eq_two_mul_card`: the handshake lemma.
* `edgeColorable_of_matchings`: one new colour per matching.
* `edgeColorable_of_shan`: the colouring with explicit constants.
* `ErdosFaberLovasz.thm_9_5`: Theorem 9.5, from Shan's Theorem 3.3.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

open Filter Finset Topology

variable {V : Type*} [DecidableEq V]

/-! ### Degrees in graphs -/

-- **Degree as a number of neighbours.** In a graph $G$ (every edge has two vertices),
-- $d_G(v) = |\{u : \{v, u\} \in G\}|$.
private theorem degree_eq_card_filter_pair [Fintype V] {G : Finset (Finset V)}
    (hG : ∀ e ∈ G, e.card = 2) (v : V) :
    degree G v = (univ.filter fun u => ({v, u} : Finset V) ∈ G).card := by
  symm
  refine card_bij (fun u _ => ({v, u} : Finset V)) (fun u hu => ?_) (fun u hu u' hu' heq => ?_)
    (fun e he => ?_)
  · rw [mem_filter] at hu ⊢
    exact ⟨hu.2, mem_insert_self _ _⟩
  · rw [mem_filter] at hu
    have hvu : v ≠ u := by
      intro h
      have := hG _ hu.2
      rw [h] at this
      simp at this
    have : u ∈ ({v, u'} : Finset V) := heq ▸ mem_insert_of_mem (mem_singleton_self u)
    rw [mem_insert, mem_singleton] at this
    rcases this with h | h
    · exact absurd h.symm hvu
    · exact h
  · rw [mem_filter] at he
    obtain ⟨x, y, -, rfl⟩ := card_eq_two.1 (hG e he.1)
    obtain ⟨he1, he2⟩ := he
    rw [mem_insert, mem_singleton] at he2
    rcases he2 with h | h
    · exact ⟨y, mem_filter.2 ⟨mem_univ _, by rw [h]; exact he1⟩, by rw [h]⟩
    · exact ⟨x, mem_filter.2 ⟨mem_univ _, by rw [h, pair_comm]; exact he1⟩, by rw [h, pair_comm]⟩

-- **Degrees are less than the order.** In a graph $G$ on the vertex type `V`,
-- $d_G(v) + 1 \le |V|$.
theorem degree_add_one_le_card [Fintype V] {G : Finset (Finset V)} (hG : ∀ e ∈ G, e.card = 2)
    (v : V) : degree G v + 1 ≤ Fintype.card V := by
  rw [degree_eq_card_filter_pair hG]
  have hsub : (univ.filter fun u => ({v, u} : Finset V) ∈ G) ⊆ univ.erase v := by
    intro u hu
    rw [mem_filter] at hu
    refine mem_erase.2 ⟨fun h => ?_, mem_univ _⟩
    have := hG _ hu.2
    rw [h] at this
    simp at this
  have h1 := card_le_card hsub
  rw [card_erase_of_mem (mem_univ v), card_univ] at h1
  have h2 : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  omega

-- **Handshake lemma.** Let $G$ be a graph on a finite set $V$, that is, a set of two-element
-- subsets of $V$, and let $d_G(v)$ be the number of edges of $G$ containing $v$. Then
-- $\sum_{v \in V} d_G(v) = 2 |G|$.
theorem sum_degree_eq_two_mul_card [Fintype V] {G : Finset (Finset V)}
    (hG : ∀ e ∈ G, e.card = 2) : ∑ v, degree G v = 2 * G.card := by
  simp only [degree, card_filter]
  rw [sum_comm]
  calc ∑ e ∈ G, ∑ v, (if v ∈ e then 1 else 0) = ∑ _e ∈ G, 2 := sum_congr rfl fun e he => by
        rw [← card_filter, filter_mem_eq_inter, univ_inter, hG e he]
    _ = 2 * G.card := by rw [sum_const, smul_eq_mul, mul_comm]

-- **Degree in a union.** $d_{\bigcup_{i \in s} F_i}(v) \le \sum_{i \in s} d_{F_i}(v)$.
private theorem degree_biUnion_le {ι : Type*} (s : Finset ι)
    (F : ι → Finset (Finset V)) (v : V) :
    degree (s.biUnion F) v ≤ ∑ i ∈ s, degree (F i) v := by
  classical
  unfold degree
  rw [filter_biUnion]
  exact card_biUnion_le

-- **Degree in a disjoint union.** If the $F_i$, $i \in s$, are pairwise disjoint, then
-- $d_{\bigcup_{i \in s} F_i}(v) = \sum_{i \in s} d_{F_i}(v)$.
private theorem degree_biUnion_eq {ι : Type*} (s : Finset ι)
    (F : ι → Finset (Finset V)) (h : (s : Set ι).PairwiseDisjoint F) (v : V) :
    degree (s.biUnion F) v = ∑ i ∈ s, degree (F i) v := by
  classical
  unfold degree
  rw [filter_biUnion, card_biUnion (h.mono fun i => filter_subset _ _)]

-- **Degree in a difference.** If $B \subseteq G$, then $d_{G \setminus B}(v) + d_B(v) =
-- d_G(v)$.
private theorem degree_sdiff_add {G B : Finset (Finset V)} (hB : B ⊆ G) (v : V) :
    degree (G \ B) v + degree B v = degree G v := by
  unfold degree
  have : (G \ B).filter (fun e => v ∈ e) = G.filter (fun e => v ∈ e) \ B.filter fun e => v ∈ e := by
    ext e
    rw [mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      rw [Finset.mem_sdiff] at h1 ⊢
      exact ⟨mem_filter.2 ⟨h1.1, h2⟩, fun h => h1.2 (mem_filter.1 h).1⟩
    · intro h
      rw [Finset.mem_sdiff, mem_filter, mem_filter] at h
      exact ⟨Finset.mem_sdiff.2 ⟨h.1.1, fun hB => h.2 ⟨hB, h.1.2⟩⟩, h.1.2⟩
  rw [this, card_sdiff_add_card_eq_card (filter_subset_filter _ hB)]

-- **Removing edges of small degree.** If $d_B(v) \le j$ for every $v$, then
-- $e_G(S, T) \le e_{G \setminus B}(S, T) + j |S|$.
private theorem eBetween_le_sdiff_add (B G : Finset (Finset V)) (S T : Finset V) (j : ℕ)
    (hB : ∀ v, degree B v ≤ j) : eBetween G S T ≤ eBetween (G \ B) S T + S.card * j := by
  refine (eBetween_le_add (fun e he => ?_) S T).trans
    (Nat.add_le_add_left (eBetween_le_card_mul hB S T) _)
  by_cases heB : e ∈ B
  · exact Or.inr heB
  · exact Or.inl (Finset.mem_sdiff.2 ⟨he, heB⟩)

/-! ### Regularising matchings -/

-- **Regularising matchings.** Let $G$ be a graph and $U_0, \dots, U_{k-1}$ vertex sets with
-- $|V \setminus U_j|$ even. Suppose that for every $j < k$ and every $B \subseteq G$ with
-- $d_B \le j$, every vertex outside $U_j$ has at least $\delta \ge 3t$ neighbours outside $U_j$
-- in $G \setminus B$, and any two disjoint vertex sets of size at least $t$ avoiding $U_j$ are
-- joined by an edge of $G \setminus B$. Then there are pairwise disjoint
-- $F_0, \dots, F_{k-1} \subseteq G$ with $d_{F_j}(v) = 0$ for $v \in U_j$ and $d_{F_j}(v) = 1$
-- for $v \notin U_j$.
private theorem exists_matchings [Fintype V] (G : Finset (Finset V)) (hG : ∀ e ∈ G, e.card = 2)
    (k : ℕ) (U : ℕ → Finset V) (t δ : ℝ) (hδ : 3 * t ≤ δ)
    (heven : ∀ j < k, Even (U j)ᶜ.card)
    (hdeg : ∀ j < k, ∀ B ⊆ G, (∀ v, degree B v ≤ j) → ∀ v ∉ U j,
      δ ≤ (((U j)ᶜ.filter fun u => ({v, u} : Finset V) ∈ G \ B).card : ℝ))
    (hjoin : ∀ j < k, ∀ B ⊆ G, (∀ v, degree B v ≤ j) → ∀ X Y : Finset V, Disjoint X (U j) →
      Disjoint Y (U j) → Disjoint X Y → t ≤ X.card → t ≤ Y.card →
      ∃ x ∈ X, ∃ y ∈ Y, ({x, y} : Finset V) ∈ G \ B) :
    ∃ F : ℕ → Finset (Finset V), (∀ j < k, F j ⊆ G) ∧
      (∀ j < k, ∀ v, degree (F j) v = if v ∈ U j then 0 else 1) ∧
      ∀ i < k, ∀ j < k, i ≠ j → Disjoint (F i) (F j) := by
  suffices H : ∀ m ≤ k, ∃ F : ℕ → Finset (Finset V), (∀ j < m, F j ⊆ G) ∧
      (∀ j < m, ∀ v, degree (F j) v = if v ∈ U j then 0 else 1) ∧
      ∀ i < m, ∀ j < m, i ≠ j → Disjoint (F i) (F j) from H k le_rfl
  intro m
  induction m with
  | zero => exact fun _ => ⟨fun _ => ∅, by simp, by simp, by simp⟩
  | succ m ihm =>
  intro hm
  obtain ⟨F, h1, h2, h3⟩ := ihm (by omega)
  set B := (range m).biUnion F with hB
  have hBG : B ⊆ G := biUnion_subset.2 fun i hi => h1 i (mem_range.1 hi)
  have hBdeg : ∀ v, degree B v ≤ m := by
    intro v
    refine (degree_biUnion_le _ _ v).trans ?_
    calc ∑ i ∈ range m, degree (F i) v ≤ ∑ _i ∈ range m, 1 := sum_le_sum fun i hi => by
          rw [h2 i (mem_range.1 hi) v]
          split_ifs <;> omega
      _ = m := by simp
  have hGB : ∀ e ∈ G \ B, e.card = 2 := fun e he => hG e (Finset.mem_sdiff.1 he).1
  obtain ⟨F', hF'sub, hF'deg⟩ := exists_matching_avoiding (G \ B) hGB (U m)
    (heven m (by omega)) t δ hδ (hdeg m (by omega) B hBG hBdeg) (hjoin m (by omega) B hBG hBdeg)
  have key : ∀ i < m, Disjoint (F i) F' := fun i hi => disjoint_left.2 fun e he heF' =>
    (Finset.mem_sdiff.1 (hF'sub heF')).2 (mem_biUnion.2 ⟨i, mem_range.2 hi, he⟩)
  refine ⟨fun i => if i = m then F' else F i, fun j hj => ?_, fun j hj v => ?_,
    fun i hi j hj hij => ?_⟩
  · by_cases hjm : j = m
    · simp only [hjm, ↓reduceIte]
      exact hF'sub.trans sdiff_subset
    · simp only [hjm, ↓reduceIte]
      exact h1 j (by omega)
  · by_cases hjm : j = m
    · simp only [hjm, ↓reduceIte]
      exact hF'deg v
    · simp only [hjm, ↓reduceIte]
      exact h2 j (by omega) v
  · by_cases him : i = m <;> by_cases hjm : j = m
    · exact absurd (him.trans hjm.symm) hij
    · simp only [him, hjm, ↓reduceIte]
      exact (key j (by omega)).symm
    · simp only [him, hjm, ↓reduceIte]
      exact key i (by omega)
    · simp only [him, hjm, ↓reduceIte]
      exact h3 i (by omega) j (by omega) hij

/-! ### The colouring -/

-- **Colouring matchings separately.** Let $G$ and $F_0, \dots, F_{k-1}$ be finite hypergraphs
-- on a set $V$ (finite sets of finite subsets of $V$), and let $d, k \in \mathbb{N}$. Suppose that
-- each $F_j$, $j < k$, is a matching: $d_{F_j}(v) \le 1$ for every $v \in V$, where $d_F(v)$ is the
-- number of edges of $F$ containing $v$. If $G \setminus \bigcup_{j < k} F_j$ is
-- $d$-edge-colourable, then $G$ is $(d + k)$-edge-colourable. Here a hypergraph is
-- $m$-edge-colourable when its edges can be coloured with colours $0, \dots, m - 1$ so that any two
-- distinct edges sharing a vertex get different colours. In the colouring constructed, an edge of
-- $G$ lying in some $F_j$, $j < k$, gets colour $d + j$ for the least such $j$.
theorem edgeColorable_of_matchings (G : Finset (Finset V)) (k d : ℕ)
    (F : ℕ → Finset (Finset V)) (hF : ∀ j < k, ∀ v, degree (F j) v ≤ 1)
    (hcol : EdgeColorable (G \ (range k).biUnion F) d) : EdgeColorable G (d + k) := by
  classical
  obtain ⟨φ₀, hφ₀⟩ := hcol
  refine ⟨fun e => if he : ∃ j < k, e ∈ F j then
      ⟨d + Nat.find he, by have := (Nat.find_spec he).1; omega⟩
    else Fin.castLE (Nat.le_add_right d k) (φ₀ e), fun e he f hf hef hint heq => ?_⟩
  have hGkmem : ∀ x ∈ G, (¬ ∃ j < k, x ∈ F j) → x ∈ G \ (range k).biUnion F := fun x hx hnx =>
    Finset.mem_sdiff.2 ⟨hx, fun hxB => by
      obtain ⟨j, hj, hxj⟩ := mem_biUnion.1 hxB
      exact hnx ⟨j, mem_range.1 hj, hxj⟩⟩
  by_cases hE : ∃ j < k, e ∈ F j <;> by_cases hHF : ∃ j < k, f ∈ F j
  · simp only [hE, hHF, ↓reduceDIte, Fin.mk.injEq, Nat.add_left_cancel_iff] at heq
    have heF := (Nat.find_spec hE).2
    have hfF := (Nat.find_spec hHF).2
    have hjk := (Nat.find_spec hE).1
    rw [← heq] at hfF
    obtain ⟨x, hx⟩ := hint
    rw [mem_inter] at hx
    have h2 : 2 ≤ degree (F (Nat.find hE)) x := by
      unfold degree
      have hsub : ({e, f} : Finset (Finset V)) ⊆ (F (Nat.find hE)).filter fun g => x ∈ g := by
        intro g hg
        rw [mem_insert, mem_singleton] at hg
        rcases hg with rfl | rfl
        · exact mem_filter.2 ⟨heF, hx.1⟩
        · exact mem_filter.2 ⟨hfF, hx.2⟩
      have := card_le_card hsub
      rwa [card_pair hef] at this
    have h1 := hF _ hjk x
    omega
  · simp only [hE, hHF, ↓reduceDIte] at heq
    have := congrArg Fin.val heq
    simp only [Fin.val_castLE] at this
    have := (φ₀ f).isLt
    omega
  · simp only [hE, hHF, ↓reduceDIte] at heq
    have := congrArg Fin.val heq
    simp only [Fin.val_castLE] at this
    have := (φ₀ e).isLt
    omega
  · simp only [hE, hHF, ↓reduceDIte] at heq
    exact hφ₀ e (hGkmem e he hE) f (hGkmem f hf hHF) hef hint
      (Fin.castLE_injective (Nat.le_add_right d k) heq)


set_option maxHeartbeats 1600000 in
-- One long proof: many real-arithmetic steps over a large local context.
/-- **Theorem 9.5 with explicit constants, from Shan's theorem.** Let $0 < p < 1$,
$0 < \eta < p/8$, $\gamma = p^2 \eta^2 / 200$, $0 < \varepsilon < p \eta / 48$ and
$0 < \nu < \gamma^2$, and let $V$ be a finite set with $n$ elements, $n$ even, $\gamma n \ge 2$
and $p n \ge 8$. A graph on $V$ is a set of two-element subsets of $V$; it is lower
$(\rho, \xi)$-regular if $e(S, T) \ge (\rho - \xi)|S||T|$ for all disjoint $S, T \subseteq V$
with $|S|, |T| \ge \xi n$, where $e(S, T)$ counts its edges between $S$ and $T$. Suppose every
$d$-regular lower $(p, \eta)$-regular graph on $V$ with $2 \le d \le n - 2$ and $d \ge p n / 4$
is $d$-edge-colourable (Shan's Theorem 3.3 at $\alpha = p/4$). Let $G$ be a lower
$(p, \varepsilon)$-regular graph on $V$ with maximum degree $\Delta$, such that
$\Delta - d_G(v) \le \nu n$ for all $v$, and
$\Delta - d_G(w) \le \sum_{v \ne w} (\Delta - d_G(v))$ for some vertex $w$ of minimum degree.
Then $G$ is $\Delta$-edge-colourable, that is $\chi'(G) = \Delta$.

This is derived here, with Shan's theorem taken as a hypothesis.

Sources:
- [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
  conjecture* (Theorem 9.5)][kang2023efl].
- [S. Shan, *Chromatic index of dense quasirandom graphs* (Theorem 3.3,
  p. 440)][shan2022chromatic]. -/
theorem edgeColorable_of_shan [Fintype V] (G : Finset (Finset V)) (hG : ∀ e ∈ G, e.card = 2)
    {p η ε ν γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hη0 : 0 < η) (hηp : η < p / 8)
    (hε0 : 0 < ε) (hεpη : ε < p * η / 48) (hν0 : 0 < ν) (hγ : γ = p ^ 2 * η ^ 2 / 200)
    (hνγ : ν < γ ^ 2) (hnγ : 2 ≤ γ * Fintype.card V) (hnp : 8 ≤ p * Fintype.card V)
    (hShan : ∀ H : Finset (Finset V), (∀ e ∈ H, e.card = 2) →
      IsLowerRegGraphOn univ H p η → ∀ d : ℕ, (∀ v, degree H v = d) → 2 ≤ d →
      d + 2 ≤ Fintype.card V → p / 4 * Fintype.card V ≤ d → EdgeColorable H d)
    (hreg : IsLowerRegGraphOn univ G p ε) {Δ : ℕ} (hΔ : ∀ v, degree G v ≤ Δ)
    (hatt : ∃ v, degree G v = Δ) (hclose : ∀ v, (Δ : ℝ) - degree G v ≤ ν * Fintype.card V)
    (heven : Even (Fintype.card V))
    (hw : ∃ w, (∀ v, degree G w ≤ degree G v) ∧
      Δ - degree G w ≤ ∑ v ∈ univ.erase w, (Δ - degree G v)) :
    EdgeColorable G Δ := by
  classical
  set n := Fintype.card V with hn
  have hnR : (0 : ℝ) < n := by
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨v₀, hv₀⟩ := hatt
  have : Nonempty V := ⟨v₀⟩
  obtain ⟨w, hwmin, hw94⟩ := hw
  /- constants -/
  have hη1 : η ≤ 1 / 8 := by linarith
  have hγ0 : 0 < γ := by
    rw [hγ]
    exact div_pos (mul_pos (pow_pos hp0 2) (pow_pos hη0 2)) (by norm_num)
  have hγp : γ ≤ p ^ 2 / 200 := by
    rw [hγ]
    have h1 : η ^ 2 ≤ 1 := by nlinarith
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg p)
    linarith
  have hγη : γ ≤ η ^ 2 / 200 := by
    rw [hγ]
    have h1 : p ^ 2 ≤ 1 := by nlinarith
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg η)
    linarith
  have hγs : γ ≤ p / 200 := hγp.trans (by nlinarith)
  have hεp : ε ≤ p / 48 := by nlinarith
  have hεη : ε ≤ η / 48 := by nlinarith
  have hνγ' : ν ≤ γ / 200 := by nlinarith
  have hγn1 : 1 ≤ γ * n / 2 := by linarith
  have hεn : ε * n ≤ p * n / 48 := by nlinarith
  have hγn : γ * n ≤ p * n / 200 := by nlinarith
  have hνn : ν * n ≤ γ * n / 200 := by nlinarith
  /- the maximum degree is linear -/
  obtain ⟨m, hmm⟩ := heven
  have hm0 : 0 < m := by
    have : 0 < n := by exact_mod_cast hnR
    omega
  have hmR : (n : ℝ) = m + m := by exact_mod_cast hmm
  have hΔlow : (p - ε) * n ≤ 2 * Δ := by
    have h := hreg.mul_le_of_degree_le hΔ hm0 (by omega) (by
      rw [← hn, hmR]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - ε) (Nat.cast_nonneg m)])
    rw [hmR]
    linarith
  have hΔn : Δ + 1 ≤ n := hv₀ ▸ degree_add_one_le_card hG v₀
  /- deficiencies -/
  set M := Δ - degree G w with hM
  have hdefM : ∀ v, Δ - degree G v ≤ M := fun v => by
    have := hwmin v
    omega
  have hMR : (M : ℝ) ≤ ν * n := by
    have h1 := hclose w
    have h2 : ((Δ - degree G w : ℕ) : ℝ) = Δ - degree G w := Nat.cast_sub (hΔ w)
    rw [hM, h2]
    exact h1
  set D := ∑ v, (Δ - degree G v) with hD
  have hDeven : Even D := by
    have h1 : D + ∑ v, degree G v = n * Δ := by
      rw [hD, ← sum_add_distrib, sum_congr rfl fun v _ => Nat.sub_add_cancel (hΔ v)]
      simp [sum_const, card_univ, hn]
    rw [sum_degree_eq_two_mul_card hG] at h1
    have h2 : Even (n * Δ) := (show Even n from ⟨m, hmm⟩).mul_right Δ
    rw [← h1] at h2
    exact (Nat.even_add.1 h2).2 (even_two_mul _)
  have hD2 : ∀ v, 2 * (Δ - degree G v) ≤ D := by
    intro v
    have h1 := hdefM v
    have h2 : D = (Δ - degree G w) + ∑ u ∈ univ.erase w, (Δ - degree G u) :=
      (add_sum_erase _ _ (mem_univ w)).symm
    omega
  have hDle : D ≤ n * M := by
    calc D ≤ ∑ _v : V, M := sum_le_sum fun v _ => hdefM v
      _ = n * M := by simp [sum_const, card_univ, hn]
  /- the sets `U j` -/
  obtain ⟨C, hC⟩ : ∃ C, C = ⌊γ * n⌋₊ := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by
    rw [hC]
    exact Nat.le_floor (by push_cast; linarith)
  have hCge : γ * n / 2 ≤ C := by
    have := Nat.lt_floor_add_one (γ * n)
    rw [← hC] at this
    linarith
  have hCle : (C : ℝ) ≤ γ * n := by
    rw [hC]
    exact Nat.floor_le (mul_pos hγ0 hnR).le
  obtain ⟨k, U, hk1, hkC, hUeven', hUle, hmult⟩ :=
    exists_sets_of_even_sum (fun v => Δ - degree G v) M C (by omega) hdefM hDeven hD2
  have hUeven : ∀ j, Even (U j)ᶜ.card := by
    intro j
    obtain ⟨c, hc⟩ := hUeven' j
    have h2 : (U j).card ≤ n := card_le_univ _
    rw [card_compl]
    exact ⟨m - c, by omega⟩
  have hUsmall : ∀ j, ((U j).card : ℝ) ≤ 2 * γ * n := by
    intro j
    have h4 : ((U j).card : ℝ) ≤ 2 * C := by exact_mod_cast hUle j
    linarith
  /- the number of matchings -/
  have hkR : (k : ℝ) ≤ 3 * γ * n := by
    have hkCR : (k : ℝ) * (2 * C) ≤ (2 * M + 1) * (2 * C) + D := by exact_mod_cast hkC
    have hDR : (D : ℝ) ≤ n * M := by exact_mod_cast hDle
    have hnM : (n : ℝ) * M ≤ n * (ν * n) := mul_le_mul_of_nonneg_left hMR hnR.le
    have hM2 : 2 * (M : ℝ) ≤ γ * n / 100 := by linarith
    by_contra hcon
    push Not at hcon
    have hA : γ * n < (k : ℝ) - 2 * M - 1 := by linarith
    have hB : γ * n ≤ 2 * (C : ℝ) := by linarith
    have hγn0 : 0 < γ * n := mul_pos hγ0 hnR
    have hAB : γ * n * (γ * n) < ((k : ℝ) - 2 * M - 1) * (2 * C) :=
      calc γ * n * (γ * n) ≤ γ * n * (2 * C) := mul_le_mul_of_nonneg_left hB hγn0.le
        _ < ((k : ℝ) - 2 * M - 1) * (2 * C) := mul_lt_mul_of_pos_right hA (by linarith)
    have hνn : ν * (n * n) < γ ^ 2 * (n * n) := mul_lt_mul_of_pos_right hνγ (mul_pos hnR hnR)
    have hexp : ((k : ℝ) - 2 * M - 1) * (2 * C) = k * (2 * C) - (2 * M + 1) * (2 * C) := by
      ring
    nlinarith
  have hkΔ : (k : ℝ) + p / 4 * n ≤ Δ := by linarith
  have hkle : k ≤ Δ := by
    have h0 : 0 ≤ p / 4 * n := mul_nonneg (by linarith) hnR.le
    have : (k : ℝ) ≤ Δ := by linarith
    exact_mod_cast this
  obtain ⟨d, hd⟩ : ∃ d, d = Δ - k := ⟨_, rfl⟩
  have hdR : p / 4 * n ≤ (d : ℝ) := by
    rw [hd, Nat.cast_sub hkle]
    linarith
  /- the matchings -/
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (ε + 8 * γ / p) * n := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = p / 4 * n := ⟨_, rfl⟩
  have hγp' : 8 * γ / p ≤ p / 25 := by
    rw [div_le_iff₀ hp0]
    nlinarith
  have hγp0 : 0 ≤ 8 * γ / p := div_nonneg (by linarith) hp0.le
  have hδ : 3 * t ≤ δ := by
    have h1 : ε + 8 * γ / p ≤ p / 48 + p / 25 := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hnR.le
    rw [ht, hδdef]
    nlinarith
  have ht0 : 0 < t := by
    rw [ht]
    exact mul_pos (by linarith) hnR
  have htε : ε * n ≤ t := by
    rw [ht]
    nlinarith
  have hpt : 4 * γ * n ≤ (p - ε) * t := by
    have hA : p / 2 ≤ p - ε := by linarith
    have hB : 8 * γ / p ≤ ε + 8 * γ / p := by linarith
    have h8 : p / 2 * (8 * γ / p) = 4 * γ := by
      field_simp
      ring
    have h1 := mul_le_mul hA hB hγp0 (by linarith)
    rw [h8] at h1
    rw [ht, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 hnR.le
  obtain ⟨F, hFG, hFdeg, hFdisj⟩ := exists_matchings G hG k U t δ hδ (fun j _ => hUeven j)
    (by
      intro j hj B hBG hBdeg v hv
      have h1 := degree_eq_card_filter_pair hG v
      have h2 := degree_eq_card_filter_pair (fun e he => hG e (hBG he)) v
      have hsub : univ.filter (fun u => ({v, u} : Finset V) ∈ G) ⊆
          ((U j)ᶜ.filter fun u => ({v, u} : Finset V) ∈ G \ B) ∪
            (univ.filter fun u => ({v, u} : Finset V) ∈ B) ∪ U j := by
        intro u hu
        rw [mem_filter] at hu
        rw [mem_union, mem_union, mem_filter, mem_filter, mem_compl, Finset.mem_sdiff]
        by_cases huB : ({v, u} : Finset V) ∈ B
        · exact Or.inl (Or.inr ⟨mem_univ _, huB⟩)
        · by_cases huU : u ∈ U j
          · exact Or.inr huU
          · exact Or.inl (Or.inl ⟨huU, hu.2, huB⟩)
      have hc := (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
      rw [← h1, ← h2] at hc
      have hBv := hBdeg v
      have hc' : degree G v ≤ ((U j)ᶜ.filter fun u => ({v, u} : Finset V) ∈ G \ B).card +
          j + (U j).card := by omega
      have hcR : (degree G v : ℝ) ≤ (((U j)ᶜ.filter fun u => ({v, u} : Finset V) ∈ G \ B).card :
          ℝ) + j + (U j).card := by exact_mod_cast hc'
      have hcl := hclose v
      have hjR : (j : ℝ) ≤ 3 * γ * n := le_trans (by exact_mod_cast hj.le) hkR
      have hUj := hUsmall j
      rw [hδdef]
      linarith)
    (by
      intro j hj B hBG hBdeg X Y hXU hYU hXY hX hY
      have hXε : ε * (univ : Finset V).card ≤ X.card := by
        rw [card_univ]
        linarith
      have hYε : ε * (univ : Finset V).card ≤ Y.card := by
        rw [card_univ]
        linarith
      have hlow := hreg X (subset_univ _) Y (subset_univ _) hXY hXε hYε
      have hup := eBetween_le_sdiff_add B G X Y j hBdeg
      have hpos : 0 < eBetween (G \ B) X Y := by
        by_contra h0
        push Not at h0
        have h0' : eBetween (G \ B) X Y = 0 := by omega
        rw [h0', zero_add] at hup
        have hupR : (eBetween G X Y : ℝ) ≤ X.card * j := by exact_mod_cast hup
        have hXpos : (0 : ℝ) < X.card := lt_of_lt_of_le ht0 hX
        have hjR : (j : ℝ) + 1 ≤ 3 * γ * n := by
          have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
          linarith
        have hY' : (p - ε) * t ≤ (p - ε) * Y.card := mul_le_mul_of_nonneg_left hY (by linarith)
        have hYj : (p - ε) * Y.card ≤ j := by
          by_contra hc
          push Not at hc
          have := mul_lt_mul_of_pos_left hc hXpos
          nlinarith
        nlinarith
      unfold eBetween at hpos
      obtain ⟨⟨x, y⟩, hxy⟩ := card_pos.1 hpos
      rw [mem_filter, mem_product] at hxy
      exact ⟨x, hxy.1.1, y, hxy.1.2, hxy.2⟩)
  /- the regular remainder -/
  obtain ⟨Bk, hBk⟩ : ∃ Bk, Bk = (range k).biUnion F := ⟨_, rfl⟩
  have hBkG : Bk ⊆ G := by
    rw [hBk]
    exact biUnion_subset.2 fun i hi => hFG i (mem_range.1 hi)
  obtain ⟨Gk, hGk⟩ : ∃ Gk, Gk = G \ Bk := ⟨_, rfl⟩
  have hGk2 : ∀ e ∈ Gk, e.card = 2 := fun e he => by
    rw [hGk] at he
    exact hG e (Finset.mem_sdiff.1 he).1
  have hBkdeg : ∀ v, degree Bk v + (Δ - degree G v) = k := by
    intro v
    rw [hBk, degree_biUnion_eq _ _ (fun i hi j hj hij =>
      hFdisj i (mem_range.1 (mem_coe.1 hi)) j (mem_range.1 (mem_coe.1 hj)) hij)]
    have hs : ∑ j ∈ range k, degree (F j) v = ((range k).filter fun j => v ∉ U j).card := by
      rw [card_eq_sum_ones, sum_filter]
      refine sum_congr rfl fun j hj => ?_
      rw [hFdeg j (mem_range.1 hj) v]
      by_cases hv : v ∈ U j <;> simp [hv]
    have hc := card_filter_add_card_filter_not (s := range k) (fun j => v ∈ U j)
    rw [card_range, hmult v] at hc
    rw [hs]
    omega
  have hGkdeg : ∀ v, degree Gk v = d := by
    intro v
    have h1 := degree_sdiff_add hBkG v
    rw [← hGk] at h1
    have h2 := hBkdeg v
    have h3 := hΔ v
    have h4 := hdefM v
    omega
  have hGkreg : IsLowerRegGraphOn univ Gk p η := by
    intro S _ T _ hST hS hT
    rw [card_univ] at hS hT
    have hηε : ε * n ≤ η * n := by nlinarith
    have hlow := hreg S (subset_univ _) T (subset_univ _) hST (by rw [card_univ]; linarith)
      (by rw [card_univ]; linarith)
    have hup := eBetween_le_sdiff_add Bk G S T k (fun v => by have := hBkdeg v; omega)
    rw [← hGk] at hup
    have hupR : (eBetween G S T : ℝ) ≤ eBetween Gk S T + S.card * k := by exact_mod_cast hup
    have hkT : (k : ℝ) ≤ (η - ε) * T.card := by
      have hA : η / 2 ≤ η - ε := by linarith
      have h1 : η / 2 * (η * n) ≤ (η - ε) * T.card :=
        mul_le_mul hA hT (by positivity) (by linarith)
      have h2 : 3 * γ * n ≤ η / 2 * (η * n) := by nlinarith
      linarith
    have hkS : (S.card : ℝ) * k ≤ S.card * ((η - ε) * T.card) :=
      mul_le_mul_of_nonneg_left hkT (Nat.cast_nonneg _)
    nlinarith
  have hd2 : 2 ≤ d := by
    have : (2 : ℝ) ≤ d := by linarith
    exact_mod_cast this
  obtain ⟨φ₀, hφ₀⟩ := hShan Gk hGk2 hGkreg d hGkdeg hd2 (by omega) hdR
  /- combining the colourings -/
  have hcomb := edgeColorable_of_matchings G k d F
    (fun j hj v => by rw [hFdeg j hj v]; split_ifs <;> omega)
    (by rw [← hBk, ← hGk]; exact ⟨φ₀, hφ₀⟩)
  rwa [show d + k = Δ by omega] at hcomb

namespace ErdosFaberLovasz

/-- **Theorem 9.5 (Glock–Kühn–Osthus), from Shan's Theorem 3.3.** Assume the graph case of Shan's
Theorem 3.3, as stated on the page *One-factorizations of regular lower-regular graphs*. Then for
every $0 < p < 1$ there are $\nu_0, \varepsilon_0 > 0$ such that for all $0 < \nu < \nu_0$ and
$0 < \varepsilon < \varepsilon_0$ there is $n_0$ with the following property for every $n \ge n_0$,
that is, for $0 < 1/n_0 \ll \nu, \varepsilon \ll p < 1$. Let $V$ be a finite set with $n$ elements
and $G$ a graph on $V$ (a set of two-element subsets of $V$) that is lower
$(p, \varepsilon)$-regular: $e_G(S, T) \ge (p - \varepsilon)|S||T|$ for all disjoint
$S, T \subseteq V$ with $|S|, |T| \ge \varepsilon n$, where $e_G(S, T)$ counts the edges of $G$
between $S$ and $T$. Let $\Delta = \Delta(G)$ be its maximum degree and
$\mathrm{def}(v) = \Delta - d_G(v)$, and suppose $\mathrm{def}(v) \le \nu n$ for every $v$, that is
$\Delta(G) - \delta(G) \le \nu n$. If $n$ is even and
$\mathrm{def}(w) \le \sum_{v \ne w} \mathrm{def}(v)$ for some vertex $w$ of minimum degree, then $G$
is $\Delta$-edge-colourable, that is $\chi'(G) = \Delta(G)$.

The theorem is derived here from Shan's theorem, which is taken as a hypothesis.

Sources:
- [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
  conjecture* (Theorem 9.5)][kang2023efl].
- [S. Glock, D. Kühn and D. Osthus, *Optimal path and cycle decompositions of dense quasirandom
  graphs* (Theorem 1.6 and the remark below it)][glock2016optimal].
- [S. Shan, *Chromatic index of dense quasirandom graphs* (Theorem 3.3,
  p. 440)][shan2022chromatic]. -/
theorem thm_9_5 (hS : ShanThm33Statement) : Thm95Statement := by
  intro p hp
  have hα : p / 4 ∈ Set.Ioc (0 : ℝ) p := ⟨by linarith [hp.1], by linarith [hp.1]⟩
  have small : ∀ c : ℝ, 0 < c → ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x < c := fun c hc =>
    (eventually_mem_nhdsWithin.mono fun x hx => Set.mem_Ioi.1 hx).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hc))
  obtain ⟨η, hηS, hη0, hηp⟩ :=
    ((hS p hp (p / 4) hα).and (small (p / 8) (by linarith [hp.1]))).exists
  set γ := p ^ 2 * η ^ 2 / 200 with hγ
  have hγ0 : 0 < γ := div_pos (mul_pos (pow_pos hp.1 2) (pow_pos hη0 2)) (by norm_num)
  filter_upwards [(small (γ ^ 2) (pow_pos hγ0 2)).prod_inl _,
    (small (p * η / 48) (div_pos (mul_pos hp.1 hη0) (by norm_num))).prod_inr _]
    with νε hν hε
  obtain ⟨ν, ε⟩ := νε
  obtain ⟨hν0, hνγ⟩ := hν
  obtain ⟨hε0, hεpη⟩ := hε
  dsimp only at hν0 hνγ hε0 hεpη ⊢
  have hbig : ∀ᶠ n : ℕ in atTop, max (2 / γ) (8 / p) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hηS η ⟨hη0, le_rfl⟩, hbig] with n hQ hn
  rintro V _ _ hV G hG hreg Δ hΔ hatt hclose heven hw
  subst hV
  have hnγ : 2 ≤ γ * Fintype.card V := by
    have := (div_le_iff₀ hγ0).1 ((le_max_left _ _).trans hn)
    linarith
  have hnp : 8 ≤ p * Fintype.card V := by
    have := (div_le_iff₀ hp.1).1 ((le_max_right _ _).trans hn)
    linarith
  exact edgeColorable_of_shan G hG hp.1 hp.2 hη0 hηp hε0 hεpη hν0 hγ hνγ hnγ hnp
    (fun H hH hHreg d hd h2 hdn hαd => hQ V rfl heven H hH hHreg d hd h2 hdn hαd)
    hreg hΔ hatt hclose heven hw

end ErdosFaberLovasz

end MathlibExt.Combinatorics.LinearHypergraph
