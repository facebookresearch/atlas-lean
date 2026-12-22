/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Basic
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Edge colourings in which every colour class has at most two edges

The colouring step of Section 5 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus,
*A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618: a hypergraph
`H` with `#H = n + t` edges admits a proper edge colouring with `n` colours, each used at most
twice, as soon as `t` disjoint pairs of edges can be matched up. A matching of the complement of the
line graph is recorded here as a set `M` of edges together with a partner map `b` on `M`.

## Main results

* `exists_coloring_of_matching`: Observation 5.2 of the paper.
* `exists_coloring_of_pairs`: Proposition 5.3 of the paper.
* `exists_coloring_of_clique_pairs`: the maximal-matching step shared by Proposition 5.4 and the
  proof of Lemma 5.1: it suffices to find `t` useful pairs inside every large clique of the line
  graph.
* `exists_pairs_of_forall`: choose `t` disjoint pairs greedily.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

open Finset Function

variable {V : Type*} [DecidableEq V]

/- **Common neighbours of two edges.** Let $H$ be a finite hypergraph on a vertex type $V$ and
let $e, f \subseteq V$ be finite sets. Their common neighbourhood in $H$ is the set of edges
$g \in H$ with $g \ne e$, $g \ne f$, $g \cap e \ne \emptyset$ and $g \cap f \ne \emptyset$. This is
$N_H(e) \cap N_H(f)$, where $N_H(e)$ is the set of edges of $H$ other than $e$ that meet $e$ (for
$e \in H$, the neighbourhood of $e$ in the line graph of $H$). -/
def commonNeighbors (H : Finset (Finset V)) (e f : Finset V) : Finset (Finset V) :=
  H.filter fun g => g ≠ e ∧ g ≠ f ∧ (g ∩ e).Nonempty ∧ (g ∩ f).Nonempty

/-- A colouring from a map `q` on edges: if `q` takes at most `n` values on `H`, at most two
edges of `H` share each value, and distinct edges with the same value are disjoint, then `H` admits
a proper edge colouring with colours in `Fin n` in which each colour is used on at most two edges.
-/
private theorem exists_coloring_of_fiber {n : ℕ} (hn : 0 < n) (H : Finset (Finset V))
    (q : Finset V → Finset V) (himg : #(H.image q) ≤ n)
    (hdisj : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → q e = q f → Disjoint e f)
    (hfib : ∀ y, #(H.filter fun e => q e = y) ≤ 2) :
    ∃ c : Finset V → Fin n, IsProperEdgeColoring H c ∧ ∀ x, #(H.filter fun e => c e = x) ≤ 2 := by
  set S := H.image q
  let σ := S.equivFin
  let c : Finset V → Fin n := fun e =>
    if h : q e ∈ S then Fin.castLE himg (σ ⟨q e, h⟩) else ⟨0, hn⟩
  have hc : ∀ e ∈ H, ∀ f ∈ H, c e = c f → q e = q f := by
    intro e he f hf h
    have he' : q e ∈ S := mem_image_of_mem q he
    have hf' : q f ∈ S := mem_image_of_mem q hf
    simp only [c, he', hf', ↓reduceDIte] at h
    have := σ.injective (Fin.castLE_injective himg h)
    simpa using congrArg Subtype.val this
  refine ⟨c, fun e he f hf hef hint h => ?_, fun x => ?_⟩
  · exact hint.ne_empty (disjoint_iff_inter_eq_empty.1 (hdisj e he f hf hef (hc e he f hf h)))
  · rcases (H.filter fun e => c e = x).eq_empty_or_nonempty with h | ⟨e₀, he₀⟩
    · simp [h]
    · refine (card_le_card fun e he => ?_).trans (hfib (q e₀))
      rw [mem_filter] at he he₀ ⊢
      exact ⟨he.1, hc e he.1 e₀ he₀.1 (he.2.trans he₀.2.symm)⟩

/-- **Colouring from a matching in the complement of the line graph**
(Kang–Kelly–Kühn–Methuku–Osthus, Observation 5.2). Let $H$ be a finite hypergraph on a vertex
type $V$ and let $n \ge 1$ be an integer. Let $M \subseteq H$, and let $b$ assign to each
$e \in M$ an edge $b(e) \in H \setminus M$ with $e \cap b(e) = \emptyset$, such that $b$ is
injective on $M$; the pairs $\{e, b(e)\}$, $e \in M$, form a matching of size $|M|$ in the
complement of the line graph of $H$. If $|H| \le n + |M|$, then $H$ has a proper edge colouring
$c$ with colours in $[n] = \{0, \dots, n-1\}$ in which every colour is used on at most two edges:
$|\{e \in H : c(e) = x\}| \le 2$ for every $x \in [n]$.

The paper states this for an $n$-vertex linear hypergraph and a matching of size exactly
$e(H) - n$; this version needs neither linearity nor $n = |V|$, and any matching with at
least $|H| - n$ pairs suffices.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Observation 5.2)][kang2023efl]. -/
theorem exists_coloring_of_matching {n : ℕ} (hn : 0 < n) (H M : Finset (Finset V))
    (b : Finset V → Finset V) (hM : M ⊆ H) (hb : ∀ e ∈ M, b e ∈ H \ M) (hbinj : Set.InjOn b M)
    (hbd : ∀ e ∈ M, Disjoint e (b e)) (hcard : #H ≤ n + #M) :
    ∃ c : Finset V → Fin n, IsProperEdgeColoring H c ∧ ∀ x, #(H.filter fun e => c e = x) ≤ 2 := by
  classical
  let q : Finset V → Finset V := fun e => if e ∈ M then b e else e
  have hkey : ∀ u ∈ H, ∀ v ∈ H, q u = q v → (u ∈ M ↔ v ∈ M) → u = v := by
    intro u hu v hv h hiff
    by_cases huM : u ∈ M
    · have hvM := hiff.1 huM
      simp only [q, huM, hvM, ↓reduceIte] at h
      exact hbinj huM hvM h
    · have hvM : v ∉ M := fun h' => huM (hiff.2 h')
      simpa [q, huM, hvM] using h
  refine exists_coloring_of_fiber hn H q ?_ ?_ ?_
  · have hsub : H.image q ⊆ H \ M := by
      intro y hy
      obtain ⟨e, he, rfl⟩ := mem_image.1 hy
      by_cases heM : e ∈ M
      · simpa [q, heM] using hb e heM
      · simp [q, heM, he]
    have := card_le_card hsub
    rw [card_sdiff_of_subset hM] at this
    omega
  · intro e he f hf hef h
    by_cases heM : e ∈ M <;> by_cases hfM : f ∈ M
    · exact absurd (hkey e he f hf h (iff_of_true heM hfM)) hef
    · simp only [q, heM, hfM, ↓reduceIte] at h
      exact h ▸ hbd e heM
    · simp only [q, heM, hfM, ↓reduceIte] at h
      exact (h ▸ hbd f hfM).symm
    · exact absurd (hkey e he f hf h (iff_of_false heM hfM)) hef
  · intro y
    by_contra hlt
    obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h₁₂, h₁₃, h₂₃⟩ := two_lt_card.1 (not_le.1 hlt)
    rw [mem_filter] at hx₁ hx₂ hx₃
    have k₁₂ := hkey x₁ hx₁.1 x₂ hx₂.1 (hx₁.2.trans hx₂.2.symm)
    have k₁₃ := hkey x₁ hx₁.1 x₃ hx₃.1 (hx₁.2.trans hx₃.2.symm)
    have k₂₃ := hkey x₂ hx₂.1 x₃ hx₃.1 (hx₂.2.trans hx₃.2.symm)
    by_cases m₁ : x₁ ∈ M <;> by_cases m₂ : x₂ ∈ M <;> by_cases m₃ : x₃ ∈ M <;> simp_all

/-- **Colouring from useful pairs** (Kang–Kelly–Kühn–Methuku–Osthus, Proposition 5.3). Let $H$
be a finite hypergraph on a vertex type $V$, let $n \ge 1$ and $t \ge 0$ be integers with
$|H| = n + t$, and let $R \subseteq H$ be a set of pairwise intersecting edges. Let
$x_0, \dots, x_{t-1}, y_0, \dots, y_{t-1} \in R$ be $2t$ distinct edges such that for every $i < t$

$$|N_H(x_i) \cap N_H(y_i)| + 2 \le n,$$

where $N_H(x_i) \cap N_H(y_i)$ is the set of edges of $H$ other than $x_i$ and $y_i$ that meet
both. Then $H$ admits a proper edge colouring with colours in $[n] = \{0, \dots, n-1\}$ in which
every colour is used on at most two edges.

The paper states this for an $n$-vertex linear hypergraph, with $t = e(H) - n$ and $2t$ distinct
pairwise intersecting edges forming useful pairs $\{x_i, y_i\}$; this version needs neither
linearity nor $n = |V|$, and asks that the $2t$ edges lie in a set $R$ of pairwise intersecting
edges (the paper's form is the case $R = \{x_0, \dots, x_{t-1}, y_0, \dots, y_{t-1}\}$).

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Proposition 5.3)][kang2023efl]. -/
theorem exists_coloring_of_pairs {n : ℕ} (hn : 0 < n) (H R : Finset (Finset V)) (hR : R ⊆ H)
    (hclique : ∀ e ∈ R, ∀ f ∈ R, e ≠ f → (e ∩ f).Nonempty) {t : ℕ} (ht : #H = n + t)
    (x y : Fin t → Finset V) (hx : ∀ i, x i ∈ R) (hy : ∀ i, y i ∈ R) (hxinj : Injective x)
    (hyinj : Injective y) (hxy : ∀ i j, x i ≠ y j)
    (huse : ∀ i, #(commonNeighbors H (x i) (y i)) + 2 ≤ n) :
    ∃ c : Finset V → Fin n, IsProperEdgeColoring H c ∧ ∀ x, #(H.filter fun e => c e = x) ≤ 2 := by
  classical
  let S : Fin t → Finset (Finset V) := fun i =>
    H.filter fun g => g ∉ R ∧ (Disjoint g (x i) ∨ Disjoint g (y i))
  have hS : ∀ i, t ≤ #(S i) := by
    intro i
    have hsub : H \ S i ⊆ insert (x i) (insert (y i) (commonNeighbors H (x i) (y i))) := by
      intro g hg
      rw [mem_sdiff, mem_filter] at hg
      by_cases hgx : g = x i
      · simp [hgx]
      by_cases hgy : g = y i
      · simp [hgy]
      have hboth : (g ∩ x i).Nonempty ∧ (g ∩ y i).Nonempty := by
        by_cases hgR : g ∈ R
        · exact ⟨hclique g hgR (x i) (hx i) hgx, hclique g hgR _ (hy i) hgy⟩
        · have h' : ¬(Disjoint g (x i) ∨ Disjoint g (y i)) := fun h => hg.2 ⟨hg.1, hgR, h⟩
          rw [not_or, not_disjoint_iff_nonempty_inter, not_disjoint_iff_nonempty_inter] at h'
          exact h'
      simp [commonNeighbors, hg.1, hgx, hgy, hboth]
    have h1 := card_le_card_sdiff_add_card (s := H) (t := S i)
    have h2 := (card_le_card hsub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (card_insert_le _ _) 1))
    have h3 := huse i
    omega
  obtain ⟨z, hzinj, hz⟩ := (all_card_le_biUnion_card_iff_exists_injective S).1 fun s => by
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · calc #s ≤ Fintype.card (Fin t) := card_le_univ s
        _ = t := Fintype.card_fin t
        _ ≤ #(S i) := hS i
        _ ≤ #(s.biUnion S) := card_le_card (subset_biUnion_of_mem S hi)
  have hzH : ∀ i, z i ∈ H := fun i => (mem_filter.1 (hz i)).1
  have hzR : ∀ i, z i ∉ R := fun i => (mem_filter.1 (hz i)).2.1
  let p : Fin t → Finset V := fun i => if Disjoint (z i) (x i) then x i else y i
  have hpR : ∀ i, p i ∈ R := fun i => by
    simp only [p]; split_ifs
    · exact hx i
    · exact hy i
  have hpd : ∀ i, Disjoint (z i) (p i) := fun i => by
    simp only [p]; split_ifs with h
    · exact h
    · exact ((mem_filter.1 (hz i)).2.2).resolve_left h
  have hpinj : Injective p := fun i j h => by
    simp only [p] at h
    split_ifs at h
    · exact hxinj h
    · exact absurd h (hxy i j)
    · exact absurd h.symm (hxy j i)
    · exact hyinj h
  let b : Finset V → Finset V := fun g => if h : ∃ i, z i = g then p h.choose else g
  have hb : ∀ i, b (z i) = p i := fun i => by
    have h : ∃ j, z j = z i := ⟨i, rfl⟩
    simp only [b, h, ↓reduceDIte]
    rw [hzinj h.choose_spec]
  refine exists_coloring_of_matching hn H (univ.image z) b ?_ ?_ ?_ ?_ ?_
  · intro g hg
    obtain ⟨i, -, rfl⟩ := mem_image.1 hg
    exact hzH i
  · intro g hg
    obtain ⟨i, -, rfl⟩ := mem_image.1 hg
    rw [hb, mem_sdiff]
    refine ⟨hR (hpR i), fun h => ?_⟩
    obtain ⟨j, -, hj⟩ := mem_image.1 h
    exact hzR j (hj ▸ hpR i)
  · intro g hg g' hg' h
    obtain ⟨i, -, rfl⟩ := mem_image.1 hg
    obtain ⟨j, -, rfl⟩ := mem_image.1 hg'
    rw [hb, hb] at h
    rw [hpinj h]
  · intro g hg
    obtain ⟨i, -, rfl⟩ := mem_image.1 hg
    rw [hb]
    exact hpd i
  · rw [card_image_of_injective _ hzinj, card_univ, Fintype.card_fin]
    exact ht.le

/-- **Reduction to useful pairs in a clique of the line graph** (Kang–Kelly–Kühn–Methuku–Osthus,
proofs of Proposition 5.4 and Lemma 5.1). Let $H$ be a finite hypergraph on a vertex type $V$, let
$n \ge 1$ be an integer, and let $t = \max(|H| - n, 0)$. Suppose that every set $R \subseteq H$ of
pairwise intersecting edges with $|H| < |R| + 2t$ contains $2t$ distinct edges
$x_0, \dots, x_{t-1}, y_0, \dots, y_{t-1}$ with $|N_H(x_i) \cap N_H(y_i)| + 2 \le n$ for every
$i < t$, where $N_H(x_i) \cap N_H(y_i)$ is the set of edges of $H$ other than $x_i$ and $y_i$ that
meet both. Then $H$ admits a proper edge colouring with colours in $[n] = \{0, \dots, n-1\}$ in
which every colour is used on at most two edges. When $|H| \le n$, no set $R \subseteq H$ satisfies
$|H| < |R| + 2t$, so the hypothesis holds trivially.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (proofs of Proposition 5.4 and Lemma 5.1)][kang2023efl]. -/
theorem exists_coloring_of_clique_pairs {n : ℕ} (hn : 0 < n) (H : Finset (Finset V))
    (hpairs : ∀ R ⊆ H, (∀ e ∈ R, ∀ f ∈ R, e ≠ f → (e ∩ f).Nonempty) →
      #H < #R + 2 * (#H - n) →
      ∃ x y : Fin (#H - n) → Finset V, (∀ i, x i ∈ R) ∧ (∀ i, y i ∈ R) ∧ Injective x ∧
        Injective y ∧ (∀ i j, x i ≠ y j) ∧ ∀ i, #(commonNeighbors H (x i) (y i)) + 2 ≤ n) :
    ∃ c : Finset V → Fin n, IsProperEdgeColoring H c ∧ ∀ x, #(H.filter fun e => c e = x) ≤ 2 := by
  classical
  by_cases hle : #H ≤ n
  · exact exists_coloring_of_matching hn H ∅ id (empty_subset _) (by simp) (by simp) (by simp)
      (by simpa using hle)
  set t := #H - n with ht_def
  have ht : #H = n + t := by omega
  let Good : Finset (Finset V) → Prop := fun M => ∃ b : Finset V → Finset V,
    (∀ e ∈ M, b e ∈ H \ M) ∧ Set.InjOn b M ∧ ∀ e ∈ M, Disjoint e (b e)
  obtain ⟨M, hMmem, hMmax⟩ := exists_max_image (H.powerset.filter Good) card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset H, id, by simp, by simp, by simp⟩⟩
  obtain ⟨hMH, b, hb, hbinj, hbd⟩ := mem_filter.1 hMmem
  rw [mem_powerset] at hMH
  by_cases htM : t ≤ #M
  · exact exists_coloring_of_matching hn H M b hMH hb hbinj hbd (by omega)
  rw [not_le] at htM
  set R := H \ (M ∪ M.image b) with hR_def
  have hRcard : #H < #R + 2 * t := by
    have h1 : #H ≤ #R + #(M ∪ M.image b) := card_le_card_sdiff_add_card
    have h2 := (card_union_le M (M.image b)).trans (Nat.add_le_add_left card_image_le _)
    omega
  have hclique : ∀ e ∈ R, ∀ f ∈ R, e ≠ f → (e ∩ f).Nonempty := by
    intro e he f hf hef
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hdisj : Disjoint e f := disjoint_iff_inter_eq_empty.2 hne
    simp only [hR_def, mem_sdiff, mem_union, not_or] at he hf
    have hgood : Good (insert e M) := by
      refine ⟨Function.update b e f, fun g hg => ?_, fun g hg g' hg' h => ?_, fun g hg => ?_⟩
      · rcases mem_insert.1 hg with rfl | hg
        · rw [Function.update_self, mem_sdiff, mem_insert, not_or]
          exact ⟨hf.1, Ne.symm hef, hf.2.1⟩
        · have hge : g ≠ e := fun h => he.2.1 (h ▸ hg)
          rw [Function.update_of_ne hge, mem_sdiff, mem_insert, not_or]
          exact ⟨(mem_sdiff.1 (hb g hg)).1, fun h => he.2.2 (mem_image.2 ⟨g, hg, h⟩),
            (mem_sdiff.1 (hb g hg)).2⟩
      · have key : ∀ g ∈ M, Function.update b e f g = b g := fun g hg =>
          Function.update_of_ne (fun h : g = e => he.2.1 (h ▸ hg)) _ _
        simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hg hg'
        rcases hg with hge | hgM <;> rcases hg' with hge' | hgM'
        · rw [hge, hge']
        · rw [hge, Function.update_self, key g' hgM'] at h
          exact absurd (mem_image.2 ⟨g', hgM', h.symm⟩) hf.2.2
        · rw [hge', Function.update_self, key g hgM] at h
          exact absurd (mem_image.2 ⟨g, hgM, h⟩) hf.2.2
        · rw [key g hgM, key g' hgM'] at h
          exact hbinj hgM hgM' h
      · rcases mem_insert.1 hg with rfl | hg
        · rwa [Function.update_self]
        · have hge : g ≠ e := fun h => he.2.1 (h ▸ hg)
          rw [Function.update_of_ne hge]
          exact hbd g hg
    have := hMmax (insert e M) (mem_filter.2 ⟨mem_powerset.2 (insert_subset he.1 hMH), hgood⟩)
    rw [card_insert_of_notMem he.2.1] at this
    omega
  obtain ⟨x, y, hx, hy, hxinj, hyinj, hxy, huse⟩ := hpairs R sdiff_subset hclique hRcard
  exact exists_coloring_of_pairs hn H R sdiff_subset hclique ht x y hx hy hxinj hyinj hxy huse

-- **Greedy choice of disjoint pairs.** If every `S ⊆ S₀` with `#S₀ < #S + 2t` contains distinct
-- `u, v` with `P u v`, then `S₀` contains `2t` distinct elements `x i, y i` with `P (x i) (y i)`.
theorem exists_pairs_of_forall {α : Type*} (P : α → α → Prop) (S₀ : Finset α) :
    ∀ t : ℕ, (∀ S ⊆ S₀, #S₀ < #S + 2 * t → ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ P u v) →
      ∃ x y : Fin t → α, (∀ i, x i ∈ S₀) ∧ (∀ i, y i ∈ S₀) ∧ Injective x ∧ Injective y ∧
        (∀ i j, x i ≠ y j) ∧ ∀ i, P (x i) (y i)
  | 0 => fun _ => ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | t + 1 => fun h => by
    classical
    obtain ⟨x, y, hx, hy, hxi, hyi, hxy, hP⟩ :=
      exists_pairs_of_forall P S₀ t fun S hS hc => h S hS (by omega)
    set S := S₀ \ (univ.image x ∪ univ.image y) with hS_def
    have hc : #S₀ < #S + 2 * (t + 1) := by
      have h1 : #S₀ ≤ #S + #(univ.image x ∪ univ.image y) := card_le_card_sdiff_add_card
      have h2 := card_union_le (univ.image x) (univ.image y)
      have h3 : #(univ.image x) ≤ t := card_image_le.trans (by simp)
      have h4 : #(univ.image y) ≤ t := card_image_le.trans (by simp)
      omega
    obtain ⟨u, hu, v, hv, huv, hPuv⟩ := h S sdiff_subset hc
    simp only [hS_def, mem_sdiff, mem_union, mem_image, mem_univ, true_and, not_or,
      not_exists] at hu hv
    refine ⟨Fin.cons u x, Fin.cons v y, fun i => ?_, fun i => ?_, ?_, ?_, fun i j => ?_,
      fun i => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hu.1
      · simpa using hx j
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hv.1
      · simpa using hy j
    · exact Fin.cons_injective_iff.2 ⟨fun ⟨j, hj⟩ => hu.2.1 j hj, hxi⟩
    · exact Fin.cons_injective_iff.2 ⟨fun ⟨j, hj⟩ => hv.2.2 j hj, hyi⟩
    · refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simpa using huv
      · simpa using fun h => hu.2.2 j' h.symm
      · simpa using hv.2.1 i'
      · simpa using hxy i' j'
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hPuv
      · simpa using hP j

end MathlibExt.Combinatorics.LinearHypergraph
