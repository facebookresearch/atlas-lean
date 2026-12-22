/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Family
import MathlibExt.Combinatorics.LinearHypergraph.Counting
import MathlibExt.Combinatorics.LinearHypergraph.Assembly.Basic
import MathlibExt.Combinatorics.LinearHypergraph.Reservoir.Graph

/-!
# Claim 1 of the proof of the Erdős–Faber–Lovász theorem

Counting facts used in Section 11 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus,
*A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618
(arXiv:2101.04698). Throughout, $H$ is a linear hypergraph on $n$ vertices, $G = H^{(2)}$ and
$U = V^{(1 - \varepsilon)}_+(G)$.

## Main results

* `IsLinear.card_le_of_mem_nearFullVerts`: (1.1) an edge with at least three vertices meeting
  $U$ has at most $\varepsilon n$ vertices.
* `IsLinear.degree_largeEdges_mul_le`, `card_filter_inter_nonempty_le_sum_degree`,
  `card_colours_meeting_le`: (1.2) a small edge meets few large edges and few colour classes
  of large edges.
* `IsLinear.card_nearFullVerts_le_of_vol`: (1.3) if edges with at least three vertices have
  volume at least $1 - \delta$, then $|U| \le 2\delta n$.
* `not_isDifficult_of_card_covered_le`: (1.3) then no small matching is difficult.
* `IsLinear.not_isDifficult_pair`: (1.4) two distinct edges are not both difficult.
* `IsLinear.degree_twoEdges_eq_of_degree_eq`: $V^{(n-1)}(H) \subseteq V^{(n-1)}(G)$ when $H$ has
  no singleton edges, and the related degree facts.
* `IsLinear.le_card_sdiff_degEq_of_not_isFull`: (11.4) for Type $A_1$.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Finset V)}

/-! ### (1.1) -/

/-- **Edges meeting $U$ are small** (Kang–Kelly–Kühn–Methuku–Osthus, Claim 1 (1.1) in the
proof of Theorem 1.1). Let $V$ be a finite set with $n = |V|$, let $H$ be a linear hypergraph on
$V$, let $G = H^{(2)}$ be the graph formed by the edges of $H$ with exactly two vertices, and
for a real number $\varepsilon$ let $U = \{v \in V : d_G(v) \ge (1 - \varepsilon) n\}$. If an
edge $e \in H$ has $|e| \ge 3$ and contains a vertex of $U$, then $|e| \le \varepsilon n$.

The paper states this for the edges $e \in H \setminus E(G)$ that meet $U$, in a hypergraph
without singleton edges; here the edge is required to have at least three vertices.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Claim 1, (1.1), in Section 11)][kang2023efl]. -/
theorem IsLinear.card_le_of_mem_nearFullVerts (hH : IsLinear H) {e : Finset V} (he : e ∈ H)
    (h3 : 3 ≤ e.card) {w : V} (hw : w ∈ e) {ε : ℝ} (hU : w ∈ nearFullVerts id H ε) :
    (e.card : ℝ) ≤ ε * Fintype.card V := by
  have h1 := hH.degree_twoEdges_add_card_le he hw h3
  have h2 : (1 - ε) * (Fintype.card V : ℝ) ≤ degree (twoEdges id H) w := mem_highDeg.1 hU
  have h1' : (degree (twoEdges id H) w : ℝ) + e.card ≤ Fintype.card V := by exact_mod_cast h1
  linarith

/-! ### (1.2) -/

/-- **Degree in the large edges.** In a linear hypergraph on $n$ vertices, every vertex lies in
at most $(n - 1)/r_0$ edges with more than $r_0$ vertices: $d_{H_{\mathrm{large}}}(w) \cdot r_0
\le n - 1$. -/
private theorem IsLinear.degree_largeEdges_mul_le (hH : IsLinear H) (r₀ : ℕ) (w : V) :
    degree (largeEdges H r₀) w * r₀ ≤ Fintype.card V - 1 := by
  have := (hH.mono (largeEdges_subset (r₀ := r₀))).degree_mul_le (v := w) (k := r₀ + 1)
    fun e he _ => (Finset.mem_filter.1 he).2
  simpa using this

-- **Degree in the large edges, real form.** $d_{H_{\mathrm{large}}}(w) \le n / r_0$ for
-- $r_0 > 0$.
theorem IsLinear.degree_largeEdges_le (hH : IsLinear H) {r₀ : ℕ} (hr₀ : 0 < r₀) (w : V) :
    (degree (largeEdges H r₀) w : ℝ) ≤ Fintype.card V / r₀ := by
  have h := hH.degree_largeEdges_mul_le r₀ w
  have h' : (degree (largeEdges H r₀) w : ℝ) * r₀ ≤ Fintype.card V := by
    have : degree (largeEdges H r₀) w * r₀ ≤ Fintype.card V := h.trans (Nat.sub_le _ _)
    exact_mod_cast this
  rw [le_div_iff₀ (by exact_mod_cast hr₀)]
  exact h'

omit [Fintype V] in
-- The number of edges of $L$ meeting $e$ is at most $\sum_{w \in e} d_L(w)$.
theorem card_filter_inter_nonempty_le_sum_degree (L : Finset (Finset V)) (e : Finset V) :
    (L.filter fun f => (f ∩ e).Nonempty).card ≤ ∑ w ∈ e, degree L w := by
  calc (L.filter fun f => (f ∩ e).Nonempty).card ≤
        (e.biUnion fun w => L.filter fun f => w ∈ f).card := by
        refine Finset.card_le_card fun f hf => ?_
        obtain ⟨hfL, w, hw⟩ := Finset.mem_filter.1 hf
        rw [Finset.mem_inter] at hw
        exact Finset.mem_biUnion.2 ⟨w, hw.2, Finset.mem_filter.2 ⟨hfL, hw.1⟩⟩
    _ ≤ ∑ w ∈ e, degree L w := Finset.card_biUnion_le

omit [Fintype V] in
-- **Colour classes meeting an edge.** If the colour classes $\varphi^{-1}(c)$, $c \in C$, of a
-- colouring of $H$ lie in $L$, then at most $|\{f \in L : f \cap e \ne \emptyset\}|$ of them meet
-- $e$.
theorem card_colours_meeting_le {α : Type*} [DecidableEq α] {HL L : Finset (Finset V)}
    (φ : Finset V → α) (C : Finset α) (hC : ∀ c ∈ C, colorClass HL φ c ⊆ L) (e : Finset V) :
    (C.filter fun c => (e ∩ covered id (colorClass HL φ c)).Nonempty).card ≤
      (L.filter fun f => (f ∩ e).Nonempty).card := by
  classical
  have hex : ∀ c ∈ C.filter fun c => (e ∩ covered id (colorClass HL φ c)).Nonempty,
      ∃ f, f ∈ colorClass HL φ c ∧ (f ∩ e).Nonempty := by
    intro c hc
    obtain ⟨-, w, hw⟩ := Finset.mem_filter.1 hc
    rw [Finset.mem_inter, mem_covered] at hw
    obtain ⟨f, hf, hwf⟩ := hw.2
    exact ⟨f, hf, w, Finset.mem_inter.2 ⟨hwf, hw.1⟩⟩
  let g : α → Finset V := fun c =>
    if h : ∃ f, f ∈ colorClass HL φ c ∧ (f ∩ e).Nonempty then h.choose else ∅
  have hg : ∀ c ∈ C.filter fun c => (e ∩ covered id (colorClass HL φ c)).Nonempty,
      g c ∈ colorClass HL φ c ∧ (g c ∩ e).Nonempty := by
    intro c hc
    have h := hex c hc
    simp only [g, dite_eq_left h]
    exact h.choose_spec
  refine Finset.card_le_card_of_injOn g (fun c hc => ?_) (fun c hc d hd hcd => ?_)
  · obtain ⟨h1, h2⟩ := hg c hc
    exact Finset.mem_filter.2 ⟨hC c (Finset.mem_filter.1 hc).1 h1, h2⟩
  · have h1 := (mem_colorClass.1 (hg c hc).1).2
    have h2 := (mem_colorClass.1 (hg d hd).1).2
    rw [← h1, ← h2]
    exact congrArg φ hcd

/-! ### (1.3) -/

omit [DecidableEq V] in
/-- **Handshake.** $\sum_v d_G(v) = \sum_{e \in G} |e|$. -/
private theorem sum_degree_eq_sum_card [DecidableEq V] (G : Finset (Finset V)) :
    ∑ v, degree G v = ∑ e ∈ G, e.card := by
  unfold degree
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.card_filter]
  congr 1
  ext v
  simp

/-- **$U$ is small when edges with at least three vertices have almost full volume**
(Kang–Kelly–Kühn–Methuku–Osthus, Claim 1 (1.3) in the proof of Theorem 1.1, first part). Let
$V$ be a finite set with $n = |V| \ge 2$, let $H$ be a linear hypergraph on $V$, let
$G = H^{(2)}$ be the graph formed by the edges of $H$ with exactly two vertices, and let
$\delta \ge 0$ and $\varepsilon \le 1/2$ be real numbers. Let
$U = \{v \in V : d_G(v) \ge (1 - \varepsilon) n\}$. If $X \subseteq H$ is a set of edges, each
with at least three vertices, whose volume

$$\mathrm{vol}(X) = \sum_{e \in X} \binom{|e|}{2} \Big/ \binom{n}{2}$$

is at least $1 - \delta$, then $|U| \le 2 \delta n$.

The paper applies this with $X$ the FPP-extremal edges when $\varphi$ is of Type B.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Claim 1, (1.3), in Section 11)][kang2023efl]. -/
theorem IsLinear.card_nearFullVerts_le_of_vol (hH : IsLinear H) {X : Finset (Finset V)}
    (hXH : X ⊆ H) (hX3 : ∀ e ∈ X, 3 ≤ e.card) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : ε ≤ 1 / 2)
    (hvol : 1 - δ ≤ vol X) (hn : 2 ≤ Fintype.card V) :
    ((nearFullVerts id H ε).card : ℝ) ≤ 2 * δ * Fintype.card V := by
  set n := Fintype.card V with hn_def
  set G := twoEdges id H with hG_def
  have hGH : G ⊆ H := by rw [hG_def, twoEdges_id]; exact Finset.filter_subset _ _
  have hG2 : ∀ e ∈ G, e.card = 2 := card_of_mem_twoEdges
  have hdisj : Disjoint G X := by
    rw [Finset.disjoint_left]
    intro e heG heX
    have := hX3 e heX
    rw [hG2 e heG] at this
    omega
  -- pair counting
  have hpairs : G.card + ∑ e ∈ X, (e.card.choose 2) ≤ n.choose 2 := by
    have h := (hH.mono (Finset.union_subset hGH hXH)).sum_choose_two_le
    rw [Finset.sum_union hdisj, ← hn_def] at h
    have hG1 : ∑ e ∈ G, (e.card.choose 2) = G.card := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun e he => by rw [hG2 e he]; rfl
    omega
  have hn2 : (0 : ℝ) < (n.choose 2 : ℕ) := by
    have : 0 < n.choose 2 := Nat.choose_pos hn
    exact_mod_cast this
  have hvol' : (1 - δ) * (n.choose 2 : ℕ) ≤ ∑ e ∈ X, ((e.card.choose 2 : ℕ) : ℝ) := by
    unfold vol at hvol
    rwa [le_div_iff₀ hn2] at hvol
  have hGc : (G.card : ℝ) ≤ δ * (n.choose 2 : ℕ) := by
    have : (G.card : ℝ) + ∑ e ∈ X, ((e.card.choose 2 : ℕ) : ℝ) ≤ (n.choose 2 : ℕ) := by
      exact_mod_cast hpairs
    linarith
  have hchoose : ((n.choose 2 : ℕ) : ℝ) = n * (n - 1) / 2 := by
    have hc : n.choose 2 * 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
    have hc' : ((n.choose 2 : ℕ) : ℝ) * 2 = n * ((n : ℝ) - 1) := by
      have := congrArg (fun m : ℕ => (m : ℝ)) hc
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at this
      exact this
    linarith
  -- handshake
  have hhand : (∑ v, (degree G v : ℝ)) = 2 * G.card := by
    have h := sum_degree_eq_sum_card G
    have h' : ∑ e ∈ G, e.card = 2 * G.card := by
      rw [Finset.card_eq_sum_ones, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e he => by simp [hG2 e he]
    rw [h'] at h
    exact_mod_cast h
  have hU : ((nearFullVerts id H ε).card : ℝ) * ((1 - ε) * n) ≤ ∑ v, (degree G v : ℝ) := by
    calc ((nearFullVerts id H ε).card : ℝ) * ((1 - ε) * n) =
          ∑ _v ∈ nearFullVerts id H ε, (1 - ε) * (n : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ nearFullVerts id H ε, (degree G v : ℝ) :=
          Finset.sum_le_sum fun v hv => mem_highDeg.1 hv
      _ ≤ ∑ v, (degree G v : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => Nat.cast_nonneg _
  have hnpos : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set u := ((nearFullVerts id H ε).card : ℝ)
  have hu0 : 0 ≤ u := Nat.cast_nonneg _
  -- u (1 - ε) n ≤ δ n (n - 1) ≤ δ n n
  have key : u * ((1 - ε) * n) ≤ δ * n * n := by
    have : u * ((1 - ε) * n) ≤ δ * (n * (n - 1)) := by
      rw [hchoose] at hGc
      nlinarith
    nlinarith
  have key2 : u * (1 - ε) ≤ δ * n := by
    have : (u * (1 - ε)) * n ≤ (δ * n) * n := by nlinarith
    exact le_of_mul_le_mul_right this hnpos
  nlinarith

omit [Fintype V] in
-- The vertex set of a single edge is that edge.
theorem covered_id_singleton (e : Finset V) : covered id ({e} : Finset (Finset V)) = e := by
  simp [covered]

/-- **No small set of edges is difficult when $U$ is small** (Kang–Kelly–Kühn–Methuku–Osthus,
Claim 1 (1.3) in the proof of Theorem 1.1, second part). Let $V$ be a finite set with
$n = |V|$, let $H$ be a hypergraph on $V$, let $G = H^{(2)}$ be the graph formed by the edges of
$H$ with exactly two vertices, and for real numbers $\varepsilon, \delta$ let
$U = \{v \in V : d_G(v) \ge (1 - \varepsilon) n\}$. Suppose that $|U| \le 2 \delta n$ and
$8 \delta < 1$. Then no set $M$ of subsets of $V$ whose union $V(M) = \bigcup_{f \in M} f$ has
at most $\delta n$ elements is difficult. Here (Definition 7.10) $M$ is difficult if
$|V \setminus U| \ge 2$ and $3 |V \setminus U| \le 4 |(V \setminus U) \cap V(M)|$.

Neither $H$ nor $M$ needs to be linear or a matching. In the paper this shows that a Type B
colouring has no difficult colour class.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Claim 1, (1.3), in Section 11)][kang2023efl]. -/
theorem not_isDifficult_of_card_covered_le {ε δ : ℝ} {M : Finset (Finset V)}
    (hU : ((nearFullVerts id H ε).card : ℝ) ≤ 2 * δ * Fintype.card V) (hδ : 8 * δ < 1)
    (hM : ((covered id M).card : ℝ) ≤ δ * Fintype.card V) : ¬ IsDifficult id H ε M := by
  rintro ⟨h2, h3⟩
  set X := univ \ nearFullVerts id H ε
  have hX : (X.card : ℝ) = Fintype.card V - (nearFullVerts id H ε).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Nat.cast_sub (Finset.card_le_univ _)]
  have hXM : (X ∩ covered id M).card ≤ (covered id M).card :=
    Finset.card_le_card Finset.inter_subset_right
  have h3' : 3 * (X.card : ℝ) ≤ 4 * (covered id M).card := by
    have : 3 * X.card ≤ 4 * (covered id M).card := h3.trans (by omega)
    exact_mod_cast this
  have h2' : (2 : ℝ) ≤ X.card := by exact_mod_cast h2
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hδ0 : 0 ≤ δ := by
    by_contra h
    have h := lt_of_not_ge h
    have : ((covered id M).card : ℝ) ≤ 0 := hM.trans (by nlinarith)
    nlinarith
  nlinarith

/-! ### (1.4) -/

/-- **Two single edges are not both difficult** (Kang–Kelly–Kühn–Methuku–Osthus, Claim 1 (1.4)
in the proof of Theorem 1.1, its key step). Let $V$ be a finite set with $n = |V|$, let $H$ be a
linear hypergraph on $V$, let $G = H^{(2)}$ be the graph formed by the edges of $H$ with exactly
two vertices, and for a real number $\varepsilon$ let
$U = \{v \in V : d_G(v) \ge (1 - \varepsilon) n\}$. Call a set $M$ of subsets of $V$ difficult
(Definition 7.10) if $|V \setminus U| \ge 2$ and $3 |V \setminus U| \le 4 |(V \setminus U) \cap
\bigcup_{f \in M} f|$. Then there are no two distinct edges $e_1, e_2 \in H$ such that both
$\{e_1\}$ and $\{e_2\}$ are difficult.

The paper concludes from this that a Type A colouring has at most one difficult colour class
containing a huge edge.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Claim 1, (1.4), in Section 11)][kang2023efl]. -/
theorem IsLinear.not_isDifficult_pair (hH : IsLinear H) {e₁ e₂ : Finset V} (h₁ : e₁ ∈ H)
    (h₂ : e₂ ∈ H) (hne : e₁ ≠ e₂) {ε : ℝ} (hd₁ : IsDifficult id H ε {e₁})
    (hd₂ : IsDifficult id H ε {e₂}) : False := by
  obtain ⟨hX2, hX₁⟩ := hd₁
  obtain ⟨-, hX₂⟩ := hd₂
  rw [covered_id_singleton] at hX₁ hX₂
  set X := univ \ nearFullVerts id H ε
  have hlin := hH e₁ h₁ e₂ h₂ hne
  have hsum : (X ∩ e₁).card + (X ∩ e₂).card ≤ X.card + (e₁ ∩ e₂).card := by
    have h := Finset.card_union_add_card_inter (X ∩ e₁) (X ∩ e₂)
    have hu : ((X ∩ e₁) ∪ (X ∩ e₂)).card ≤ X.card :=
      Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
    have hi : ((X ∩ e₁) ∩ (X ∩ e₂)).card ≤ (e₁ ∩ e₂).card :=
      Finset.card_le_card fun x hx => by
        simp only [Finset.mem_inter] at hx ⊢
        exact ⟨hx.1.2, hx.2.2⟩
    omega
  have ha₁ : (X ∩ e₁).card ≤ X.card := Finset.card_le_card Finset.inter_subset_left
  have ha₂ : (X ∩ e₂).card ≤ X.card := Finset.card_le_card Finset.inter_subset_left
  have hX : X.card = 2 := by omega
  have hsub₁ : X ⊆ e₁ := by
    have : X ∩ e₁ = X := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    rw [← this]; exact Finset.inter_subset_right
  have hsub₂ : X ⊆ e₂ := by
    have : X ∩ e₂ = X := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    rw [← this]; exact Finset.inter_subset_right
  have : X.card ≤ (e₁ ∩ e₂).card := Finset.card_le_card (Finset.subset_inter hsub₁ hsub₂)
  omega

/-! ### Vertices of high degree -/

omit [Fintype V] in
/-- **Degree split.** If every edge of $H$ has at least two vertices, then
$d_H(w) = d_G(w) + |\{e \ni w : |e| \ge 3\}|$. -/
private theorem degree_eq_degree_twoEdges_add (h2 : ∀ e ∈ H, 2 ≤ e.card) (w : V) :
    degree H w = degree (twoEdges id H) w + (H.filter fun e => w ∈ e ∧ 3 ≤ e.card).card := by
  unfold degree
  rw [twoEdges_id, Finset.filter_filter, ← Finset.card_union_of_disjoint]
  · congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨he, hw⟩
      have := h2 e he
      by_cases h : e.card = 2
      · exact Or.inl ⟨he, h, hw⟩
      · exact Or.inr ⟨he, hw, by omega⟩
    · rintro (⟨he, -, hw⟩ | ⟨he, hw, -⟩) <;> exact ⟨he, hw⟩
  · rw [Finset.disjoint_filter]
    intro e _ h h'
    omega

/-- **Degree bounds at high-degree vertices.** In a linear hypergraph whose edges have at least
two vertices, $d_G(w) + 2t \le n - 1$ and $d_H(w) = d_G(w) + t$, where $t$ is the number of
edges at $w$ with at least three vertices. -/
private theorem IsLinear.degree_le_and_twoEdges (hH : IsLinear H) (h2 : ∀ e ∈ H, 2 ≤ e.card)
    (w : V) :
    ∃ t, degree H w = degree (twoEdges id H) w + t ∧
      degree (twoEdges id H) w + 2 * t ≤ Fintype.card V - 1 :=
  ⟨_, degree_eq_degree_twoEdges_add h2 w, hH.degree_twoEdges_add_two_mul_le w⟩

-- $d_H(w) \le n - 1$ when every edge has at least two vertices.
theorem IsLinear.degree_le_card_sub_one' (hH : IsLinear H) (h2 : ∀ e ∈ H, 2 ≤ e.card) (w : V) :
    degree H w ≤ Fintype.card V - 1 := by
  obtain ⟨t, h, h'⟩ := hH.degree_le_and_twoEdges h2 w
  omega

/-- $V^{(n-1)}(H) \subseteq V^{(n-1)}(G)$ when every edge has at least two vertices. -/
private theorem IsLinear.degree_twoEdges_eq_of_degree_eq (hH : IsLinear H)
    (h2 : ∀ e ∈ H, 2 ≤ e.card) {w : V} (hw : degree H w = Fintype.card V - 1) :
    degree (twoEdges id H) w = Fintype.card V - 1 := by
  obtain ⟨t, h, h'⟩ := hH.degree_le_and_twoEdges h2 w
  omega

/-- A vertex with $d_H(w) \ge n - 2$ has $d_G(w) \ge n - 3$. -/
private theorem IsLinear.le_degree_twoEdges_of_le_degree (hH : IsLinear H)
    (h2 : ∀ e ∈ H, 2 ≤ e.card) {w : V} (hw : Fintype.card V - 2 ≤ degree H w) :
    Fintype.card V - 3 ≤ degree (twoEdges id H) w := by
  obtain ⟨t, h, h'⟩ := hH.degree_le_and_twoEdges h2 w
  omega

-- **High-degree vertices lie in $U$.** If $3 \le \varepsilon n$, every vertex with
-- $d_H(w) \ge n - 2$ lies in $U$.
theorem IsLinear.mem_nearFullVerts_of_le_degree (hH : IsLinear H) (h2 : ∀ e ∈ H, 2 ≤ e.card)
    {ε : ℝ} (hε : 3 ≤ ε * Fintype.card V) {w : V} (hw : Fintype.card V - 2 ≤ degree H w) :
    w ∈ nearFullVerts id H ε := by
  have h := hH.le_degree_twoEdges_of_le_degree h2 hw
  refine mem_highDeg.2 ?_
  have h' : ((Fintype.card V - 3 : ℕ) : ℝ) ≤ degree (twoEdges id H) w := by exact_mod_cast h
  have h'' : (Fintype.card V : ℝ) - 3 ≤ ((Fintype.card V - 3 : ℕ) : ℝ) := by
    rcases le_or_gt 3 (Fintype.card V) with h3 | h3
    · rw [Nat.cast_sub h3]; simp
    · have : (Fintype.card V : ℝ) < 3 := by exact_mod_cast h3
      have : (0 : ℝ) ≤ ((Fintype.card V - 3 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
  linarith

/-! ### (11.4) for Type A₁ -/

/-- **The defect set of Type $A_1$ is large** (Kang–Kelly–Kühn–Methuku–Osthus, (11.4) in the
proof of Theorem 1.1, for Type $A_1$). Let $V$ be a finite set with $n = |V|$, let $H$ be a
linear hypergraph on $V$ all of whose edges have at least two vertices, let $G = H^{(2)}$ be the
graph formed by the edges of $H$ with exactly two vertices, and let $\rho, \varepsilon$ be real
numbers. Let $U = \{v \in V : d_G(v) \ge (1 - \varepsilon) n\}$ and
$V^{(n-1)}(H) = \{v \in V : d_H(v) = n - 1\}$. Suppose that $H$ is not
$(\rho, \varepsilon)$-full, i.e. (Definition 2.2) it is not the case that both
$|U| \ge (1 - 10\varepsilon) n$ and $|\{v \in V : d_G(v) = n - 1\}| \ge (\rho - 15\varepsilon) n$.
If $|U| > (1 - 10\varepsilon) n$, then
$|U \setminus V^{(n-1)}(H)| \ge (1 - \rho + 5\varepsilon) n$.

In the paper $U \setminus V^{(n-1)}(H)$ is the defect set $S$ of Type $A_1$ in (11.3).

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* ((11.4) in Section 11)][kang2023efl]. -/
theorem IsLinear.le_card_sdiff_degEq_of_not_isFull (hH : IsLinear H) (h2 : ∀ e ∈ H, 2 ≤ e.card)
    {ρ ε : ℝ} (hfull : ¬ IsFull H ρ ε)
    (hU : (1 - 10 * ε) * Fintype.card V < (nearFullVerts id H ε).card) :
    (1 - ρ + 5 * ε) * Fintype.card V ≤
      ((nearFullVerts id H ε \ degEq H (Fintype.card V - 1)).card : ℝ) := by
  have hnot : ((degEq (twoEdges id H) (Fintype.card V - 1)).card : ℝ) <
      (ρ - 15 * ε) * Fintype.card V := by
    by_contra h
    exact hfull ⟨hU.le, le_of_not_gt h⟩
  have hsub : degEq H (Fintype.card V - 1) ⊆ degEq (twoEdges id H) (Fintype.card V - 1) :=
    fun w hw => mem_degEq.2 (hH.degree_twoEdges_eq_of_degree_eq h2 (mem_degEq.1 hw))
  have h1 : ((nearFullVerts id H ε).card : ℝ) ≤
      (nearFullVerts id H ε \ degEq H (Fintype.card V - 1)).card +
        (degEq H (Fintype.card V - 1)).card := by
    have := Finset.card_le_card_sdiff_add_card (s := nearFullVerts id H ε)
      (t := degEq H (Fintype.card V - 1))
    exact_mod_cast this
  have h2' : ((degEq H (Fintype.card V - 1)).card : ℝ) ≤
      (degEq (twoEdges id H) (Fintype.card V - 1)).card := by
    exact_mod_cast Finset.card_le_card hsub
  linarith

end MathlibExt.Combinatorics.LinearHypergraph
