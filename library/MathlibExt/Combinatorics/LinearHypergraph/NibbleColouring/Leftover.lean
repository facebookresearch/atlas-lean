/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.Nibble
public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.Tools
public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.Absorption
public import MathlibExt.Combinatorics.LinearHypergraph.NibbleColouring.Random
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The leftover colouring lemma

This file proves Lemma 8.3 (the leftover colouring lemma) of D. Y. Kang, T. Kelly, D. Kühn,
A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198
(2023), 537–618 (arXiv:2101.04698), from Theorem 4.6′ and Lemma 7.11.

The colours are split into $t = \lceil 4/\gamma \rceil$ groups $C_1, \dots, C_t$. Theorem 4.6′
colours the leftover hypergraph $H_{\mathrm{rem}}$ from each group, avoiding at each edge the
colours whose matchings it meets. Each edge then picks one of the $t$ colourings uniformly at
random; McDiarmid's inequality and a union bound give a choice for which every colour class
covers at most $\gamma n / 2$ vertices. The extended matchings are absorbable by smallness, and
Lemma 7.11 completes them.

## Main results

* `div_le_card_filter_mod`: every residue class modulo $t$ in $\{0, \dots, m-1\}$ has at least
  $\lfloor m/t \rfloor$ elements.
* `lemma_8_3`: Lemma 8.3, from Theorem 4.6′ and Lemma 7.11.
-/

@[expose] public section

open Filter Finset Topology

namespace MathlibExt.Combinatorics.LinearHypergraph

section Reindex

variable {V : Type*} [DecidableEq V] {ι κ κ' : Type*} {E : ι → Finset V}

omit [DecidableEq V] in
/-- Reindexing a family of edge-disjoint matchings along an injective map gives a family of
edge-disjoint matchings. -/
private theorem IsMatchingSystem.comp {s : Finset ι} {N : κ → Finset ι} (h : IsMatchingSystem E s N)
    {σ : κ' → κ} (hσ : Function.Injective σ) : IsMatchingSystem E s fun c => N (σ c) :=
  ⟨fun c => h.1 (σ c), fun _ _ hcd => h.2 (hσ.ne hcd)⟩

/-- Reindexing a family with perfect coverage of $U$ keeps perfect coverage of $U$. -/
private theorem PerfectCoverage.comp {N : κ → Finset ι} {U : Finset V} (h : PerfectCoverage E N U)
    (σ : κ' → κ) : PerfectCoverage E (fun c => N (σ c)) U :=
  fun c => h (σ c)

/-- Reindexing a family with nearly-perfect coverage of $U$ with defects in $S$ along an
injective map keeps it. -/
private theorem NearlyPerfectCoverage.comp [Fintype κ] [Fintype κ'] {N : κ → Finset ι}
    {U S : Finset V} (h : NearlyPerfectCoverage E N U S) {σ : κ' → κ}
    (hσ : Function.Injective σ) : NearlyPerfectCoverage E (fun c => N (σ c)) U S := by
  refine ⟨fun u hu => le_trans ?_ (h.1 u hu), fun c => h.2 (σ c)⟩
  refine card_le_card_of_injOn σ ?_ hσ.injOn
  intro c hc
  rw [mem_coe, mem_filter] at hc ⊢
  exact ⟨mem_univ _, hc.2⟩

end Reindex

namespace ErdosFaberLovasz

open MathlibExt.Combinatorics.SimpleGraph.LocallySparse

-- Residue classes. For $t > 0$ and $j < t$, at least $\lfloor m/t \rfloor$ of the numbers
-- $0, \dots, m - 1$ are congruent to $j$ modulo $t$.
theorem div_le_card_filter_mod {m t j : ℕ} (ht : 0 < t) (hj : j < t) :
    m / t ≤ ((univ : Finset (Fin m)).filter fun x => x.val % t = j).card := by
  have hlt : ∀ q : Fin (m / t), q.val * t + j < m := by
    intro q
    have h1 : q.val + 1 ≤ m / t := q.isLt
    have h2 : (q.val + 1) * t ≤ m / t * t := Nat.mul_le_mul_right _ h1
    have h3 : m / t * t ≤ m := Nat.div_mul_le_self m t
    nlinarith
  calc m / t = (univ : Finset (Fin (m / t))).card := by simp
    _ ≤ _ := by
      refine card_le_card_of_injOn (fun q => (⟨q.val * t + j, hlt q⟩ : Fin m)) ?_ ?_
      · intro q _
        rw [mem_coe, mem_filter]
        refine ⟨mem_univ _, ?_⟩
        simp only
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      · intro q _ q' _ h
        simp only [Fin.mk.injEq, Nat.add_right_cancel_iff] at h
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right ht h)

/-- **The leftover colouring lemma for fixed constants.** Let $\rho, \varepsilon, \gamma, \xi$
be reals with $0 < \gamma < 1$, and let $r \ge 2$, $n \ge 1$ and $D$ be integers with
$100/\gamma^2 \le D \le n$, $n^{1/2} \le \gamma^2 D/20$ and
$2n \exp\bigl(-\gamma^2 n/(8r)\bigr) < 1$. Assume the following two instances of results of
Kang, Kelly, Kühn, Methuku and Osthus for this $r$ and $n$.

* Theorem 4.6′ with $\alpha = 1/2$: for every linear hypergraph $H$ (any two distinct edges
  share at most one vertex) on a set of $n$ vertices whose edges have at most $r$ vertices,
  every integer $D' \ge n^{1/2}$ with $d_H(v) \le D'$ for every vertex $v$, where $d_H(v)$ is
  the number of edges containing $v$, every finite set $C'$ of colours with
  $|C'| \ge \tfrac32 D'$ and all sets $C'(e) \subseteq C'$ with $|C'(e)| \le D'/4$ for
  $e \in H$, some proper edge colouring $\varphi$ of $H$ (intersecting distinct edges get
  distinct colours) takes its colours from $C'$ and gives each edge $e$ a colour
  $\varphi(e) \notin C'(e)$.
* Lemma 7.11 with constants $\rho, \varepsilon, \gamma, \xi$: for every linear hypergraph $H$
  on a set $V$ of $n$ vertices, with $G$ the graph of its two-vertex edges and $U$ the set of
  vertices whose $G$-degree is at least $(1 - \varepsilon) n$, every $R \subseteq E(G)$, every
  $S \subseteq U$ with $|S| > (\gamma + \varepsilon) n$ if $|U| > (1 - 10\varepsilon) n$, every
  integer $k \le \gamma n$ and pairwise edge-disjoint matchings $N_1, \dots, N_k$ in $H$ such
  that each $(H, N_i, R, S)$ is $(\rho, \varepsilon, \gamma, \xi)$-absorbable by smallness, or
  absorbable by typicality with $N_i$ not difficult (Definitions 7.5 and 7.10 of the paper),
  there are pairwise edge-disjoint matchings $N'_i \supseteq N_i$ in $H$ with
  $N'_i \setminus N_i \subseteq R$ having perfect coverage of $U$ if
  $|U| \le (1 - 10\varepsilon) n$ and nearly-perfect coverage of $U$ (defects in $S$)
  otherwise.

Fix a linear hypergraph $H$ on a set $V$ of $n$ vertices; let $G$ be the graph of its
two-vertex edges and $U$ the set of vertices whose $G$-degree is at least $(1 - \varepsilon) n$.
Let $C$ be a finite colour set with $\gamma D/2 \le |C| \le \gamma D$, and
$(M_c)_{c \in C}$ matchings of $H$, pairwise edge-disjoint, with $|V(M_c)| \le \gamma n/2$,
where $V(M)$ is the union of the edges of $M$. Let $R \subseteq E(G) \setminus \bigcup_c M_c$ be a
$(\rho, 10\gamma, \xi, \varepsilon)$-absorber relative to $\{V, U\}$ (Definition 7.2 of the paper).
Let $H_{\mathrm{rem}} \subseteq H \setminus (R \cup \bigcup_c M_c)$ have every vertex degree
at most $\gamma^2 D/20$ and every edge of at most $r$ vertices, each edge meeting $V(M_c)$ for
at most $\gamma^2 D/100$ colours $c$. Let $S \subseteq U$ with $|S| > (\gamma + \varepsilon) n$
if $|U| > (1 - 10\varepsilon) n$. Then there are pairwise edge-disjoint matchings
$(N_c)_{c \in C}$ in $H$ with $M_c \subseteq N_c$ and
$$H_{\mathrm{rem}} \subseteq \bigcup_{c \in C} (N_c \setminus M_c) \subseteq
H_{\mathrm{rem}} \cup R,$$
having perfect coverage of $U$ (every $N_c$ covers $U$) if $|U| \le (1 - 10\varepsilon) n$, and
otherwise nearly-perfect coverage of $U$, defects in $S$: no vertex of $U$ is missed by two of
the $N_c$, and each $N_c$ misses no vertex of $U$ outside $S$ and at most one inside it.

This deterministic core of Lemma 8.3 is derived here; the proof colours $H_{\mathrm{rem}}$ by
Theorem 4.6′ and then extends the colour classes by Lemma 7.11.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 8.3)][kang2023efl]. -/
theorem leftover_core {ρ ε γ ξ : ℝ} {r n D : ℕ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hr : 2 ≤ r)
    (hn1 : 1 ≤ n) (hD100 : 100 / γ ^ 2 ≤ (D : ℝ)) (hDn : D ≤ n)
    (hD' : (n : ℝ) ^ (1 / 2 : ℝ) ≤ γ ^ 2 * D / 20)
    (hexp : 2 * n * Real.exp (-(γ ^ 2 / (8 * r) * n)) < 1)
    (h46n : ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ (H : Finset (Finset V)) (D : ℕ), IsLinear H → (∀ e ∈ H, e.card ≤ r) →
        (n : ℝ) ^ (1 / 2 : ℝ) ≤ D → (∀ v, degree H v ≤ D) →
      ∀ (C : Type) [Fintype C] [DecidableEq C], (1 + 1 / 2) * D ≤ (Fintype.card C : ℝ) →
      ∀ forb : Finset V → Finset C, (∀ e ∈ H, ((forb e).card : ℝ) ≤ 1 / 2 * D / 2) →
      ∃ φ : Finset V → C, IsProperEdgeColoring H φ ∧ ∀ e ∈ H, φ e ∉ forb e)
    (h711n : ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ H : Finset (Finset V), IsLinear H → ∀ R : Finset (Finset V), R ⊆ twoEdges id H →
      ∀ S : Finset V, S ⊆ nearFullVerts id H ε →
        ((1 - 10 * ε) * n < (nearFullVerts id H ε).card → (γ + ε) * n < (S.card : ℝ)) →
      ∀ k : ℕ, (k : ℝ) ≤ γ * n → ∀ N : Fin k → Finset (Finset V), IsMatchingSystem id H N →
        (∀ i, AbsorbableBySmallness id H (N i) R S ρ ε γ ξ ∨
          (AbsorbableByTypicality id H (N i) R S ρ ε γ ξ ∧ ¬ IsDifficult id H ε (N i))) →
      ∃ N' : Fin k → Finset (Finset V), IsMatchingSystem id H N' ∧
        (∀ i, N i ⊆ N' i ∧ N' i \ N i ⊆ R) ∧
        (((nearFullVerts id H ε).card : ℝ) ≤ (1 - 10 * ε) * n →
          PerfectCoverage id N' (nearFullVerts id H ε)) ∧
        ((1 - 10 * ε) * n < (nearFullVerts id H ε).card →
          NearlyPerfectCoverage id N' (nearFullVerts id H ε) S))
    {V : Type} [Fintype V] [DecidableEq V] (hV : Fintype.card V = n)
    (H : Finset (Finset V)) (hlin : IsLinear H)
    (C : Type) [Fintype C] (hC1 : γ * D / 2 ≤ (Fintype.card C : ℝ))
    (hC2 : (Fintype.card C : ℝ) ≤ γ * D)
    (M : C → Finset (Finset V)) (hM : IsMatchingSystem id H M)
    (hMc : ∀ c, ((covered id (M c)).card : ℝ) ≤ γ * n / 2)
    (R : Finset (Finset V)) (hR : R ⊆ twoEdges id H \ univ.biUnion M)
    (hRabs : IsAbsorber id H {univ, nearFullVerts id H ε} R ρ (10 * γ) ξ ε)
    (Hrem : Finset (Finset V)) (hHrem : Hrem ⊆ H \ (R ∪ univ.biUnion M))
    (hdeg : ∀ v, (degree Hrem v : ℝ) ≤ γ ^ 2 * D / 20) (hcard : ∀ e ∈ Hrem, e.card ≤ r)
    (hHM : ∀ e ∈ Hrem, ((univ.filter fun c => (e ∩ covered id (M c)).Nonempty).card : ℝ) ≤
      γ ^ 2 * D / 100)
    (S : Finset V) (hS : S ⊆ nearFullVerts id H ε)
    (hSU : (1 - 10 * ε) * n < (nearFullVerts id H ε).card → (γ + ε) * n < (S.card : ℝ)) :
    ∃ N : C → Finset (Finset V), IsMatchingSystem id H N ∧ (∀ c, M c ⊆ N c) ∧
      Hrem ⊆ univ.biUnion (fun c => N c \ M c) ∧
      univ.biUnion (fun c => N c \ M c) ⊆ Hrem ∪ R ∧
      (((nearFullVerts id H ε).card : ℝ) ≤ (1 - 10 * ε) * n →
        PerfectCoverage id N (nearFullVerts id H ε)) ∧
      ((1 - 10 * ε) * n < (nearFullVerts id H ε).card →
        NearlyPerfectCoverage id N (nearFullVerts id H ε) S) := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hγ2 : 0 < γ ^ 2 := by positivity
  have hDpos : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) hD100
  have hγD : 100 ≤ γ ^ 2 * D := by
    have := (div_le_iff₀ hγ2).1 hD100
    linarith
  have hDnr : (D : ℝ) ≤ n := by exact_mod_cast hDn
  have hHremH : Hrem ⊆ H := hHrem.trans sdiff_subset
  -- the colour groups
  set m := Fintype.card C with hm
  set t := ⌈4 / γ⌉₊ with ht
  have ht4 : 4 / γ ≤ (t : ℝ) := Nat.le_ceil _
  have ht0 : 0 < t := Nat.ceil_pos.2 (by positivity)
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht0
  have ht5 : (t : ℝ) ≤ 5 / γ := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 4 / γ)
    have h2 : (1 : ℝ) ≤ 1 / γ := by rw [le_div_iff₀ hγ0]; linarith
    have h3 : 4 / γ + 1 ≤ 5 / γ := by
      have : 5 / γ = 4 / γ + 1 / γ := by ring
      linarith
    linarith
  set eC := Fintype.equivFin C with heC
  set part : C → Fin t := fun c => ⟨(eC c).val % t, Nat.mod_lt _ ht0⟩ with hpart
  set Cp : Fin t → Finset C := fun j => univ.filter fun c => part c = j with hCp
  have hCpcard : ∀ j, m / t ≤ (Cp j).card := by
    intro j
    have h1 := div_le_card_filter_mod (m := m) ht0 j.isLt
    have h2 : (Cp j).map eC.toEmbedding =
        (univ : Finset (Fin m)).filter fun x => x.val % t = j.val := by
      ext x
      simp only [Finset.mem_map, mem_filter, mem_univ, true_and, hCp, hpart,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact congrArg Fin.val hc
      · intro hx
        exact ⟨eC.symm x, Fin.ext (by simpa using hx), by simp⟩
    rw [← h2, card_map] at h1
    exact h1
  have hCpreal : ∀ j, γ ^ 2 * D / 10 - 1 ≤ ((Cp j).card : ℝ) := by
    intro j
    have hq : (m : ℝ) < t * (((m / t : ℕ) : ℝ) + 1) := by
      have h := Nat.div_add_mod m t
      have h' := Nat.mod_lt m ht0
      have : m < t * (m / t + 1) := by nlinarith
      exact_mod_cast this
    have h1 : (m : ℝ) / t - 1 < ((m / t : ℕ) : ℝ) := by
      have : (m : ℝ) / t < ((m / t : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ htpos]
        linarith
      linarith
    have h2 : ((m / t : ℕ) : ℝ) ≤ (Cp j).card := by exact_mod_cast hCpcard j
    have h3 : γ * D / 2 / (5 / γ) ≤ (m : ℝ) / t :=
      div_le_div₀ (by positivity) hC1 htpos ht5
    have h4 : γ * D / 2 / (5 / γ) = γ ^ 2 * D / 10 := by field_simp; ring
    linarith
  -- the colourings of Theorem 4.6'
  set D' := ⌈γ ^ 2 * D / 20⌉₊ with hD'def
  have hD'lo : γ ^ 2 * D / 20 ≤ (D' : ℝ) := Nat.le_ceil _
  have hD'hi : (D' : ℝ) < γ ^ 2 * D / 20 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hφex : ∀ j : Fin t, ∃ φ : Finset V → {c // c ∈ Cp j}, IsProperEdgeColoring Hrem φ ∧
      ∀ e ∈ Hrem, φ e ∉ (univ.filter fun c : {c // c ∈ Cp j} =>
        (e ∩ covered id (M c.1)).Nonempty) := by
    intro j
    refine h46n V hV Hrem D' (hlin.mono hHremH) hcard (hD'.trans hD'lo) ?_ {c // c ∈ Cp j} ?_
      _ ?_
    · intro v
      have : (degree Hrem v : ℝ) ≤ D' := (hdeg v).trans hD'lo
      exact_mod_cast this
    · rw [Fintype.card_coe]
      have := hCpreal j
      nlinarith
    · intro e he
      have h1 : (univ.filter fun c : {c // c ∈ Cp j} => (e ∩ covered id (M c.1)).Nonempty).card ≤
          (univ.filter fun c => (e ∩ covered id (M c)).Nonempty).card := by
        refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
        intro c hc
        rw [mem_coe, mem_filter] at hc ⊢
        exact ⟨mem_univ _, hc.2⟩
      have h2 : ((univ.filter fun c : {c // c ∈ Cp j} =>
          (e ∩ covered id (M c.1)).Nonempty).card : ℝ) ≤ γ ^ 2 * D / 100 :=
        (by exact_mod_cast h1 : (_ : ℝ) ≤ _).trans (hHM e he)
      linarith
  choose φ hφproper hφforb using hφex
  -- the random choice of a colouring for every edge
  set w : C → {e // e ∈ Hrem} → ℝ := fun c e =>
    if ((φ (part c) e.1 : {c' // c' ∈ Cp (part c)}) : C) = c then (e.1.card : ℝ) else 0 with hw
  have hw0 : ∀ c e, 0 ≤ w c e := fun c e => by
    simp only [hw]
    split_ifs <;> positivity
  have hwr : ∀ c e, w c e ≤ r := fun c e => by
    simp only [hw]
    split_ifs
    · exact_mod_cast hcard e.1 e.2
    · positivity
  have hwsum : ∀ c, ∑ e, w c e ≤ n := by
    intro c
    set T := Hrem.filter fun f => ((φ (part c) f : {c' // c' ∈ Cp (part c)}) : C) = c with hT
    have h1 : ∑ e, w c e = ∑ f ∈ T, (f.card : ℝ) := by
      simp only [hw]
      rw [Finset.sum_coe_sort Hrem (fun f =>
        if ((φ (part c) f : {c' // c' ∈ Cp (part c)}) : C) = c then (f.card : ℝ) else 0),
        hT, sum_filter]
    have hdisj : ∀ f ∈ T, ∀ f' ∈ T, f ≠ f' → Disjoint (id f) (id f') := by
      intro f hf f' hf' hne
      rw [mem_filter] at hf hf'
      by_contra hnd
      have hint := not_disjoint_iff_nonempty_inter.1 hnd
      exact hφproper (part c) f hf.1 f' hf'.1 hne hint (Subtype.ext (hf.2.trans hf'.2.symm))
    have h2 : ∑ f ∈ T, (f.card : ℝ) = ((T.biUnion id).card : ℝ) := by
      rw [card_biUnion hdisj, Nat.cast_sum]
      rfl
    have h3 : (T.biUnion id).card ≤ n := hV ▸ card_le_univ _
    rw [h1, h2]
    exact_mod_cast h3
  have : Nonempty (Fin t) := ⟨⟨0, ht0⟩⟩
  set f : C → ({e // e ∈ Hrem} → Fin t) → ℝ := fun c x => wcount (w c) {part c} x with hf
  have hγt : 4 ≤ γ * t := by
    rw [div_le_iff₀ hγ0] at ht4
    linarith
  have hmean : ∀ c, uexp (f c) ≤ γ * n / 4 := by
    intro c
    have h := uexp_wcount (w c) ({part c} : Finset (Fin t))
    simp only [card_singleton, Fintype.card_fin, Nat.cast_one] at h
    have h' : uexp (f c) = 1 / t * ∑ e, w c e := h
    rw [h']
    have h1 := hwsum c
    have h2 : 1 / (t : ℝ) * ∑ e, w c e ≤ 1 / t * n :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 1 / (t : ℝ) * n ≤ γ * n / 4 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ htpos]
      nlinarith [mul_le_mul_of_nonneg_right hγt hn0.le]
    linarith
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hbad : ∀ c, uprob (fun x => γ * n / 2 < f c x) ≤
      2 * Real.exp (-(γ ^ 2 / (8 * r) * n)) := by
    intro c
    by_cases hS0 : ∑ e, w c e ^ 2 = 0
    · have hw00 : ∀ e, w c e = 0 := by
        intro e
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => sq_nonneg (w c e))).1 hS0 e
          (mem_univ _)
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      have hf0 : ∀ x, f c x = 0 := by
        intro x
        simp only [hf, wcount, hw00, ite_self, sum_const_zero]
      have h0 : uprob (fun x => γ * n / 2 < f c x) = 0 := by
        unfold uprob
        rw [filter_false_of_mem fun x _ => by
          rw [hf0 x]
          exact not_lt.2 (by positivity)]
        simp
      rw [h0]
      positivity
    · have hSpos : 0 < ∑ e, w c e ^ 2 :=
        lt_of_le_of_ne (sum_nonneg fun e _ => sq_nonneg _) (Ne.symm hS0)
      have hSle : ∑ e, w c e ^ 2 ≤ r * n :=
        (sum_sq_le_mul_sum (w c) (hw0 c) (hwr c)).trans
          (mul_le_mul_of_nonneg_left (hwsum c) (by positivity))
      have hmc := hmean c
      have htpos' : 0 < γ * n / 4 := by positivity
      have h1 := uprob_le_abs_sub_ge (f c) (w c) (hw0 c)
        (fun e x y hxy => abs_wcount_sub_le (w c) (hw0 c) {part c} e x y hxy) htpos'
      have h2 : uprob (fun x => γ * n / 2 < f c x) ≤
          uprob (fun x => γ * n / 4 ≤ |f c x - uexp (f c)|) := by
        apply uprob_mono
        intro x hx
        rw [abs_of_nonneg (by linarith)]
        linarith
      have h3 : -2 * (γ * n / 4) ^ 2 / ∑ e, w c e ^ 2 ≤ -(γ ^ 2 / (8 * r) * n) := by
        rw [div_le_iff₀ hSpos]
        have h4 : γ ^ 2 / (8 * r) * n * ∑ e, w c e ^ 2 ≤ γ ^ 2 / (8 * r) * n * (r * n) :=
          mul_le_mul_of_nonneg_left hSle (by positivity)
        have h5 : γ ^ 2 / (8 * r) * n * (r * n) = 2 * (γ * n / 4) ^ 2 := by
          field_simp
          ring
        nlinarith
      calc uprob (fun x => γ * n / 2 < f c x)
          ≤ uprob (fun x => γ * n / 4 ≤ |f c x - uexp (f c)|) := h2
        _ ≤ 2 * Real.exp (-2 * (γ * n / 4) ^ 2 / ∑ e, w c e ^ 2) := h1
        _ ≤ 2 * Real.exp (-(γ ^ 2 / (8 * r) * n)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) (by norm_num)
  have hmn : (m : ℝ) ≤ n := by
    have : γ * D ≤ (D : ℝ) := by nlinarith
    linarith
  have hsumP : ∑ c, uprob (fun x => γ * n / 2 < f c x) < 1 := by
    calc ∑ c, uprob (fun x => γ * n / 2 < f c x)
        ≤ ∑ _c : C, 2 * Real.exp (-(γ ^ 2 / (8 * r) * n)) := sum_le_sum fun c _ => hbad c
      _ = m * (2 * Real.exp (-(γ ^ 2 / (8 * r) * n))) := by simp [hm]
      _ ≤ n * (2 * Real.exp (-(γ ^ 2 / (8 * r) * n))) :=
          mul_le_mul_of_nonneg_right hmn (by positivity)
      _ < 1 := by linarith [hexp]
  obtain ⟨x, hx⟩ := exists_forall_not_of_sum_uprob_lt_one (univ : Finset C)
    (fun c x => γ * n / 2 < f c x) hsumP
  have hfx : ∀ c, f c x ≤ γ * n / 2 := fun c => not_lt.1 (hx c (mem_univ _))
  -- the colour classes of the chosen colouring
  set col : {e // e ∈ Hrem} → C := fun e => (φ (x e) e.1).1 with hcol
  have hcolpart : ∀ e, part (col e) = x e := fun e => (mem_filter.1 (φ (x e) e.1).2).2
  have hcolφ : ∀ e c, col e = c → (φ (part c) e.1).1 = c := by
    intro e c h
    have h1 : part c = x e := by
      rw [← h]
      exact hcolpart e
    rw [h1]
    exact h
  set K : C → Finset (Finset V) := fun c =>
    (univ.filter fun e => col e = c).map (Function.Embedding.subtype _) with hK
  have hmemK : ∀ c g, g ∈ K c ↔ ∃ hg : g ∈ Hrem, col ⟨g, hg⟩ = c := by
    intro c g
    simp only [hK, Finset.mem_map, mem_filter, mem_univ, true_and,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨e.2, he⟩
    · rintro ⟨hg, h⟩
      exact ⟨⟨g, hg⟩, h, rfl⟩
  have hKcov : ∀ c, ((covered id (K c)).card : ℝ) ≤ f c x := by
    intro c
    have h1 : (covered id (K c)).card ≤ ∑ g ∈ K c, g.card := by
      unfold covered
      exact card_biUnion_le
    have h2 : ∑ g ∈ K c, (g.card : ℝ) =
        ∑ e ∈ univ.filter (fun e => col e = c), (e.1.card : ℝ) := by
      simp only [hK]
      rw [sum_map]
      rfl
    have h3 : ∑ e ∈ univ.filter (fun e => col e = c), (e.1.card : ℝ) ≤ f c x := by
      rw [sum_filter]
      simp only [hf, wcount]
      refine sum_le_sum fun e _ => ?_
      split_ifs with h1 h2 h2
      · simp [hw, hcolφ e c h1]
      · exact absurd (mem_singleton.2 ((hcolpart e).symm.trans (congrArg part h1))) h2
      · exact hw0 c e
      · exact le_rfl
    calc ((covered id (K c)).card : ℝ) ≤ ∑ g ∈ K c, (g.card : ℝ) := by exact_mod_cast h1
      _ = _ := h2
      _ ≤ _ := h3
  -- the extended matchings
  set N0 : C → Finset (Finset V) := fun c => M c ∪ K c with hN0
  have hKHrem : ∀ c g, g ∈ K c → g ∈ Hrem := fun c g hg => ((hmemK c g).1 hg).1
  have hHremnotM : ∀ g ∈ Hrem, ∀ c, g ∉ M c := by
    intro g hg c hgM
    have h := hHrem hg
    rw [Finset.mem_sdiff, mem_union, not_or] at h
    exact h.2.2 (mem_biUnion.2 ⟨c, mem_univ _, hgM⟩)
  have hHremnotR : ∀ g ∈ Hrem, g ∉ R := by
    intro g hg hgR
    have h := hHrem hg
    rw [Finset.mem_sdiff, mem_union, not_or] at h
    exact h.2.1 hgR
  have hMnotR : ∀ c, ∀ g ∈ M c, g ∉ R := by
    intro c g hg hgR
    exact (Finset.mem_sdiff.1 (hR hgR)).2 (mem_biUnion.2 ⟨c, mem_univ _, hg⟩)
  have hKdisjM : ∀ c g, g ∈ K c → Disjoint g (covered id (M c)) := by
    intro c g hg
    obtain ⟨hgH, hcol'⟩ := (hmemK c g).1 hg
    have h := hφforb (x ⟨g, hgH⟩) g hgH
    rw [mem_filter, not_and] at h
    have h' := h (mem_univ _)
    rw [Finset.not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at h'
    rw [← hcol']
    exact h'
  have hN0sys : IsMatchingSystem id H N0 := by
    refine ⟨fun c => ⟨?_, ?_⟩, ?_⟩
    · intro g hg
      rcases mem_union.1 hg with h | h
      · exact (hM.1 c).1 h
      · exact hHremH (hKHrem c g h)
    · intro g hg g' hg' hne
      change Disjoint g g'
      rcases mem_union.1 hg with h | h <;> rcases mem_union.1 hg' with h' | h'
      · exact (hM.1 c).2 h h' hne
      · exact (hKdisjM c g' h').symm.mono_left (subset_biUnion_of_mem id h)
      · exact (hKdisjM c g h).mono_right (subset_biUnion_of_mem id h')
      · obtain ⟨hgH, hgc⟩ := (hmemK c g).1 h
        obtain ⟨hgH', hgc'⟩ := (hmemK c g').1 h'
        by_contra hnd
        have hint := not_disjoint_iff_nonempty_inter.1 hnd
        exact hφproper (part c) g hgH g' hgH' hne hint
          (Subtype.ext ((hcolφ _ c hgc).trans (hcolφ _ c hgc').symm))
    · intro c c' hcc'
      rw [disjoint_left]
      intro g hg hg'
      rcases mem_union.1 hg with h | h <;> rcases mem_union.1 hg' with h' | h'
      · exact disjoint_left.1 (hM.2 hcc') h h'
      · exact hHremnotM g (hKHrem c' g h') c h
      · exact hHremnotM g (hKHrem c g h) c' h'
      · obtain ⟨hgH, hgc⟩ := (hmemK c g).1 h
        obtain ⟨hgH', hgc'⟩ := (hmemK c' g).1 h'
        exact hcc' (hgc.symm.trans hgc')
  have hN0cov : ∀ c, ((covered id (N0 c)).card : ℝ) ≤ γ * n := by
    intro c
    have h1 : covered id (N0 c) = covered id (M c) ∪ covered id (K c) := by
      ext v
      simp only [mem_covered, hN0, mem_union]
      constructor
      · rintro ⟨g, hg | hg, hv⟩
        · exact Or.inl ⟨g, hg, hv⟩
        · exact Or.inr ⟨g, hg, hv⟩
      · rintro (⟨g, hg, hv⟩ | ⟨g, hg, hv⟩)
        · exact ⟨g, Or.inl hg, hv⟩
        · exact ⟨g, Or.inr hg, hv⟩
    have h2 : ((covered id (M c) ∪ covered id (K c)).card : ℝ) ≤
        (covered id (M c)).card + (covered id (K c)).card := by
      exact_mod_cast card_union_le _ _
    rw [h1]
    linarith [hKcov c, hfx c, hMc c]
  -- Lemma 7.11
  set Nf : Fin m → Finset (Finset V) := fun i => N0 (eC.symm i) with hNf
  have hNfsys : IsMatchingSystem id H Nf := hN0sys.comp eC.symm.injective
  have hk : (m : ℝ) ≤ γ * n := hC2.trans (mul_le_mul_of_nonneg_left hDnr hγ0.le)
  have habs : ∀ i, AbsorbableBySmallness id H (Nf i) R S ρ ε γ ξ ∨
      (AbsorbableByTypicality id H (Nf i) R S ρ ε γ ξ ∧ ¬ IsDifficult id H ε (Nf i)) := by
    intro i
    left
    refine ⟨{univ, nearFullVerts id H ε}, ⟨hS, hR.trans sdiff_subset, (hN0sys.1 _).1,
      (hN0sys.1 _).2, mem_insert_of_mem (mem_singleton_self _), mem_insert_self _ _, hRabs,
      ?_⟩, ?_⟩
    · intro g hg
      rcases mem_union.1 hg with h | h
      · exact hMnotR _ g h
      · exact hHremnotR g (hKHrem _ g h)
    · rw [hV]
      exact hN0cov _
  obtain ⟨N', hN'sys, hN'ext, hN'perf, hN'near⟩ :=
    h711n V hV H hlin R (hR.trans sdiff_subset) S hS hSU m hk Nf hNfsys habs
  have hNfe : ∀ c, Nf (eC c) = N0 c := fun c => by simp [hNf]
  refine ⟨fun c => N' (eC c), hN'sys.comp eC.injective, fun c => ?_, ?_, ?_,
    fun h => (hN'perf h).comp eC, fun h => (hN'near h).comp eC.injective⟩
  · calc M c ⊆ N0 c := subset_union_left
      _ = Nf (eC c) := (hNfe c).symm
      _ ⊆ N' (eC c) := (hN'ext _).1
  · intro g hg
    have hgK : g ∈ K (col ⟨g, hg⟩) := (hmemK _ g).2 ⟨hg, rfl⟩
    refine mem_biUnion.2 ⟨col ⟨g, hg⟩, mem_univ _, Finset.mem_sdiff.2 ⟨?_, hHremnotM g hg _⟩⟩
    have h : g ∈ Nf (eC (col ⟨g, hg⟩)) := by
      rw [hNfe]
      exact mem_union_right _ hgK
    exact (hN'ext _).1 h
  · intro g hg
    obtain ⟨c, -, hgc⟩ := mem_biUnion.1 hg
    obtain ⟨hgN, hgM⟩ := Finset.mem_sdiff.1 hgc
    by_cases hgf : g ∈ Nf (eC c)
    · rw [hNfe] at hgf
      rcases mem_union.1 hgf with h | h
      · exact absurd h hgM
      · exact mem_union_left _ (hKHrem c g h)
    · exact mem_union_right _ ((hN'ext _).2 (Finset.mem_sdiff.2 ⟨hgN, hgf⟩))

/-- **Leftover colouring lemma (Lemma 8.3), from Theorem 4.6′ and Lemma 7.11.** Assume
Theorem 4.6′ (in the form: for $\alpha \in (0, 1)$, $r \ge 2$ and all sufficiently large $n$, a
linear hypergraph on $n$ vertices with edges of at most $r$ vertices and maximum degree at most
an integer $D \ge n^{1/2}$ has, for every finite colour set $C$ with $|C| \ge (1 + \alpha) D$
and all forbidden sets $C(e) \subseteq C$ of size at most $\alpha D/2$, a proper edge colouring
$\varphi$ into $C$ with $\varphi(e) \notin C(e)$) and Lemma 7.11 (in the form: for $\rho,
\varepsilon$ small, then $\gamma$ small, then $\xi$ small and $n$ large, pairwise edge-disjoint
matchings $N_1, \dots, N_k$, $k \le \gamma n$, of a linear hypergraph on $n$ vertices, each
absorbable by smallness or absorbable by typicality and not difficult, extend by edges of $R$ to
matchings with perfect or nearly-perfect coverage of $U$, see below). Then Lemma 8.3 holds in the
following form.

There are $\rho_0, \varepsilon_0 > 0$ such that for all $\rho \in (0, \rho_0)$ and
$\varepsilon \in (0, \varepsilon_0)$ there is $\gamma_0 > 0$ such that for all
$\gamma \in (0, \gamma_0)$ there are $r_0$ and $\xi_0 > 0$ such that for all integers
$r \ge r_0$ and all $\xi \in (0, \xi_0)$ there is $n_0$ such that for all $n \ge n_0$ and every
integer $D$ with $n^{2/3} \le D \le n$ the following holds. Fix a linear hypergraph $H$ (any
two distinct edges share at most one vertex) on a set $V$ of $n$ vertices; $G$ is the graph of
its two-vertex edges and $U$ the set of vertices whose $G$-degree is at least $(1 - \varepsilon) n$.
Suppose that

* (L1) $C$ is a finite colour set with $\gamma D/2 \le |C| \le \gamma D$;
* (L2) $(M_c)_{c \in C}$ are matchings of $H$, pairwise edge-disjoint, with
  $|V(M_c)| \le \gamma n/2$, where $V(M)$ is the union of the edges of $M$;
* (L3) $R \subseteq E(G) \setminus \bigcup_c M_c$ is a $(\rho, 10\gamma, \xi, \varepsilon)$-absorber
  relative to $\{V, U\}$ (Definition 7.2 of the paper);
* (L4) $H_{\mathrm{rem}} \subseteq H \setminus (R \cup \bigcup_c M_c)$ has every vertex degree at
  most $\gamma^2 D/20$ and every edge of at most $r$ vertices, and each edge of
  $H_{\mathrm{rem}}$ meets $V(M_c)$ for at most $\gamma^2 D/100$ colours $c$;
* (L5) $S \subseteq U$, with $|S| > (\gamma + \varepsilon) n$ if $|U| > (1 - 10\varepsilon) n$.

Then there are pairwise edge-disjoint matchings $(N_c)_{c \in C}$ in $H$ with $M_c \subseteq N_c$
and
$$H_{\mathrm{rem}} \subseteq \bigcup_{c \in C} (N_c \setminus M_c) \subseteq
H_{\mathrm{rem}} \cup R,$$
having perfect coverage of $U$ (every $N_c$ covers $U$) if $|U| \le (1 - 10\varepsilon) n$, and
otherwise nearly-perfect coverage of $U$, defects in $S$: no vertex of $U$ is missed by two of
the $N_c$, and each $N_c$ misses no vertex of $U$ outside $S$ and at most one inside it.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 8.3)][kang2023efl]. -/
theorem lemma_8_3 (h46 : Thm46wStatement) (h711 : Lemma711Statement) : Lemma83Statement := by
  have small : ∀ c : ℝ, 0 < c → ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x < c := fun c hc =>
    (eventually_mem_nhdsWithin.mono fun x hx => Set.mem_Ioi.1 hx).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hc))
  filter_upwards [h711] with ρε h1
  obtain ⟨ρ, ε⟩ := ρε
  dsimp only at h1 ⊢
  filter_upwards [h1, small 1 one_pos] with γ h2 hγ
  obtain ⟨hγ0, hγ1⟩ := hγ
  filter_upwards [(eventually_ge_atTop 2).prod_inl _, h2.prod_inr _] with rξ hr h3
  obtain ⟨r, ξ⟩ := rξ
  dsimp only at hr h3 ⊢
  have h46r := h46 (1 / 2) ⟨by norm_num, by norm_num⟩ r hr
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨Y0, hY0⟩ := eventually_atTop.1
    (eventually_rpow_le_mul (a := 3 / 4) (by norm_num) (c := γ ^ 2 / 20) (by positivity))
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  filter_upwards [h3, h46r, eventually_ge_atTop 1,
    hpow.eventually_ge_atTop (max (100 / γ ^ 2) Y0),
    eventually_mul_exp_neg_lt_one (c := γ ^ 2 / (8 * r)) (by positivity) 2]
    with n h4 h5 hn1 hnY hnexp
  intro D hD1 hD2 V _ _ hV H hlin C _ _ hC1 hC2 M hM hMc R hR hRabs Hrem hHrem hdeg hcard hHM
    S hS hSU
  have hD100 : 100 / γ ^ 2 ≤ (D : ℝ) := ((le_max_left _ _).trans hnY).trans hD1
  have hD' : (n : ℝ) ^ (1 / 2 : ℝ) ≤ γ ^ 2 * D / 20 := by
    have hy : Y0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := (le_max_right _ _).trans hnY
    have h := hY0 _ hy
    have he : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 4 : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    rw [he] at h
    calc (n : ℝ) ^ (1 / 2 : ℝ) ≤ γ ^ 2 / 20 * (n : ℝ) ^ (2 / 3 : ℝ) := h
      _ ≤ γ ^ 2 / 20 * D := mul_le_mul_of_nonneg_left hD1 (by positivity)
      _ = γ ^ 2 * D / 20 := by ring
  have hexp : 2 * n * Real.exp (-(γ ^ 2 / (8 * r) * n)) < 1 := by
    have hle : (n : ℝ) ^ (2 / 3 : ℝ) ≤ n := by
      calc (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
        _ = n := Real.rpow_one _
    have h1 : Real.exp (-(γ ^ 2 / (8 * r) * n)) ≤
        Real.exp (-(γ ^ 2 / (8 * r) * (n : ℝ) ^ (2 / 3 : ℝ))) := by
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ γ ^ 2 / (8 * r))
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * n)
    linarith
  exact leftover_core hγ0 hγ1 hr hn1 hD100 hD2 hD' hexp h5 h4 hV H hlin C hC1 hC2 M hM hMc R hR
    hRabs Hrem hHrem hdeg hcard hHM S hS hSU

end ErdosFaberLovasz

end MathlibExt.Combinatorics.LinearHypergraph
