/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.Reservoir
import MathlibExt.Combinatorics.LinearHypergraph.Reservoir.Graph
import MathlibExt.Combinatorics.SimpleGraph.GFFactor

/-!
# A regularising reservoir (Lemma 10.4)

Lemma 10.4 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618 (arXiv:2101.04698), numbered
as in arXiv v2: if $H$ is $(\rho, \varepsilon)$-full, every
$(\rho/2, \xi, \xi, \varepsilon)$-absorber $R_{\mathrm{abs}}$ extends to a reservoir
$R_{\mathrm{abs}} \cup R_{\mathrm{reg}}$ with prescribed degrees.

The proof follows the paper. The vertices of low degree get edges to a fixed set $S$ of
vertices of degree $n - 1$; the remaining vertices $W$ get a factor of $G[W] - R_{\mathrm{abs}}$
with degrees in $[f - 1, f]$ (Claim 1), supplied by `exists_factor_of_minDegree`. The paper's
$U \cup U'$ is the set $W = V^{(1 - 20\varepsilon/\rho)}_+(G)$ here.

## Main results

* `exists_regularisingReservoir_of_bounds`: the construction, with explicit numerical
  hypotheses.
* `lemma_10_4`: Lemma 10.4.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Filter Finset Topology

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A vertex of degree $n - 1$ in a graph $G$ is adjacent to every other vertex. -/
private theorem pair_mem_of_degree_eq {G : Finset (Finset V)} (hG : ∀ e ∈ G, e.card = 2) {s : V}
    (hs : degree G s = Fintype.card V - 1) {u : V} (hu : u ≠ s) : ({s, u} : Finset V) ∈ G := by
  have hsub : nbr G s ⊆ univ.erase s := fun x hx =>
    mem_erase.2 ⟨fun h => notMem_nbr_self hG s (h ▸ hx), mem_univ _⟩
  have heq : nbr G s = univ.erase s := by
    refine eq_of_subset_of_card_le hsub ?_
    rw [card_erase_of_mem (mem_univ _), card_univ, ← hs, degree_eq_card_nbr hG]
  have : u ∈ nbr G s := heq ▸ mem_erase.2 ⟨hu, mem_univ _⟩
  rw [pair_comm]
  exact mem_nbr.1 this

/-- **A regularising reservoir, with explicit constants** (Kang–Kelly–Kühn–Methuku–Osthus, Lemma
10.4). Let $\rho, \varepsilon, \xi$ be real numbers with $0 < \rho \le 1/45$,
$0 < \varepsilon \le \rho^2/240$ and $\xi \le \rho$. Let $V$ be a finite vertex set with $n = |V|$
such that $\varepsilon n \ge 1$, $\xi n \ge 2$ and $\rho n \ge 8$, let $H$ be a hypergraph on $V$ (a
set of subsets of $V$, not necessarily linear) and let $\mathcal V$ be a family of subsets of $V$
with $V \in \mathcal V$. Let $G = H^{(2)}$ be the set of edges of $H$ with exactly two vertices,
$U = \{v : d_G(v) \ge (1 - \varepsilon) n\}$ and $G'$ the set of edges of $G$ that meet $U$. Assume
that $H$ is $(\rho, \varepsilon)$-full and let $R_{\mathrm{abs}}$ be a
$(\rho/2, \xi, \xi, \varepsilon)$-absorber for $\mathcal V$. Then there is a $(\rho, \xi,
\varepsilon, R_{\mathrm{abs}}, \mathcal V)$-regularising reservoir $R_{\mathrm{reg}}$; in particular
$R_{\mathrm{reg}} \subseteq G \setminus R_{\mathrm{abs}}$.

$H$ is $(\rho, \varepsilon)$-full (Definition 2.2) when at least $(1 - 10\varepsilon) n$ vertices
$u$ have $d_G(u) \ge (1 - \varepsilon) n$ and at least $(\rho - 15\varepsilon) n$ vertices $v$ have
$d_G(v) = n - 1$. Given a $(\rho/2, \xi, \xi, \varepsilon)$-absorber $R_{\mathrm{abs}}$ for
$\mathcal V$, a set $R_{\mathrm{reg}}$ is a $(\rho, \xi, \varepsilon, R_{\mathrm{abs}}, \mathcal
V)$-regularising reservoir (Definition 10.1) when $R_{\mathrm{reg}} \subseteq G \setminus
R_{\mathrm{abs}}$ and $R_{\mathrm{res}} = R_{\mathrm{abs}} \cup R_{\mathrm{reg}}$ satisfies (R1)
$\bigl|d_{R_{\mathrm{res}}}(v) - \rho\, d_G(v)\bigr| \le \xi n$ for every $v \in U$ and (R2)
$\max(\rho\, d_G(w), (\rho - 20\varepsilon) n) \le d_{R_{\mathrm{res}}}(w) \le \rho (1 -
\varepsilon) n + \xi n$ for every vertex $w \notin U$. A $(\rho, \gamma, \xi, \varepsilon)$-absorber
for a family $\mathcal V$ of subsets of $V$ (Definition 7.2) is a set $R \subseteq G'$ that is
$(\rho, \gamma, G')$-typical with respect to $\mathcal V$ and upper $(\rho, \xi, G')$-regular
(Definition 7.1).

The paper states the lemma for a hierarchy of constants, a linear hypergraph and
$|\mathcal V| \le n^{\log n}$; this version fixes explicit constants and needs neither linearity nor
the bound on $|\mathcal V|$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 10.4)][kang2023efl]. -/
theorem exists_regularisingReservoir_of_bounds {H 𝒱 Rabs : Finset (Finset V)} {ρ ε ξ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 45) (hε0 : 0 < ε) (hερ : ε ≤ ρ ^ 2 / 240)
    (hξρ : ξ ≤ ρ) (hεn : 1 ≤ ε * Fintype.card V) (hξn : 2 ≤ ξ * Fintype.card V)
    (hρn : 8 ≤ ρ * Fintype.card V) (hfull : IsFull H ρ ε) (h𝒱 : univ ∈ 𝒱)
    (hRabs : IsAbsorber id H 𝒱 Rabs (ρ / 2) ξ ξ ε) :
    ∃ Rreg, IsRegularisingReservoir H 𝒱 Rabs Rreg ρ ξ ε := by
  set n := Fintype.card V with hn_def
  set G := twoEdges id H with hG_def
  set U := nearFullVerts id H ε with hU_def
  have hG2 : ∀ e ∈ G, e.card = 2 := fun e he => card_eq_two_of_mem_twoEdges he
  have hRabsG : Rabs ⊆ G := hRabs.1.trans (filter_subset _ _)
  have hRabs2 : ∀ e ∈ Rabs, e.card = 2 := fun e he => hG2 e (hRabsG he)
  have hnpos : (0 : ℝ) < n := by
    by_contra h
    have h' : (n : ℝ) ≤ 0 := not_lt.1 h
    nlinarith
  have hn1 : 1 ≤ n := by exact_mod_cast hnpos
  -- (10.1): upper bound on the absorber degrees
  have hRabs_up : ∀ v, (degree Rabs v : ℝ) ≤ ρ * n / 2 + ξ * n := by
    intro v
    have h := (hRabs.2.1 univ h𝒱 v).1
    rw [inter_univ, inter_univ, ← degree_eq_card_nbr hRabs2] at h
    have hcard : ((nbr (nearFullGraph id H ε) v).card : ℝ) ≤ n := by
      exact_mod_cast card_le_univ _
    rw [abs_le] at h
    nlinarith
  have hdG_le : ∀ v, (degree G v : ℝ) ≤ n := by
    intro v
    have h' : degree G v ≤ n := (degree_le_card_sub_one hG2 v).trans (Nat.sub_le _ _)
    exact_mod_cast h'
  -- constants
  set c : ℝ := 20 * ε / ρ with hc_def
  have hρc : ρ * c = 20 * ε := by rw [hc_def]; field_simp
  have hcρ : c ≤ ρ := by
    rw [hc_def, div_le_iff₀ hρ0]
    nlinarith
  have hcε : ε ≤ c := by
    rw [hc_def, le_div_iff₀ hρ0]
    nlinarith
  -- the set `W = U ∪ U'` and its complement `L`
  set W := highDeg G (1 - c) with hW_def
  set L := univ \ W with hL_def
  have hUW : U ⊆ W := by
    intro u hu
    rw [hU_def, nearFullVerts, mem_highDeg] at hu
    rw [hW_def, mem_highDeg]
    nlinarith
  have hLW : ∀ w ∈ L, w ∉ W := fun w hw => (mem_sdiff.1 hw).2
  have hLcard : (L.card : ℝ) ≤ 10 * ε * n := by
    have h1 : L.card + W.card = n := by
      rw [hL_def, card_sdiff_add_card_eq_card (subset_univ _), card_univ]
    have h2 : U.card ≤ W.card := card_le_card hUW
    have h3 := hfull.1
    have h1' : (L.card : ℝ) + W.card = n := by exact_mod_cast h1
    have h2' : (U.card : ℝ) ≤ W.card := by exact_mod_cast h2
    change (1 - 10 * ε) * (n : ℝ) ≤ (U.card : ℝ) at h3
    linarith
  -- the set `S` of `⌈(ρ - 20ε)n⌉` vertices of degree `n - 1`
  set S0 := degEq G (n - 1) with hS0_def
  set k0 : ℕ := ⌈(ρ - 20 * ε) * n⌉₊ with hk0_def
  have hk0_nonneg : 0 ≤ (ρ - 20 * ε) * n := by nlinarith
  have hk0_lt : (k0 : ℝ) < (ρ - 20 * ε) * n + 1 := Nat.ceil_lt_add_one hk0_nonneg
  have hk0_ge : (ρ - 20 * ε) * n ≤ k0 := Nat.le_ceil _
  have hk0_le : k0 ≤ S0.card := by
    have h := hfull.2
    change (ρ - 15 * ε) * (n : ℝ) ≤ (S0.card : ℝ) at h
    have : (k0 : ℝ) ≤ S0.card := by nlinarith
    exact_mod_cast this
  obtain ⟨S, hSS0, hScard⟩ := exists_subset_card_eq hk0_le
  have hS0U : S0 ⊆ U := by
    intro s hs
    rw [hS0_def, mem_degEq] at hs
    rw [hU_def, nearFullVerts, mem_highDeg, ← hG_def, hs]
    have : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn1]; simp
    rw [this]
    nlinarith
  have hSW : ∀ s ∈ S, s ∈ W := fun s hs => hUW (hS0U (hSS0 hs))
  have hSadj : ∀ s ∈ S, ∀ u, u ≠ s → ({s, u} : Finset V) ∈ G := fun s hs u hu =>
    pair_mem_of_degree_eq hG2 (mem_degEq.1 (hSS0 hs)) hu
  -- edges from each low-degree vertex `w ∈ L` to `S`
  have hE : ∀ w, ∃ E ⊆ (S.image fun s => ({s, w} : Finset V)) \ Rabs,
      (w ∈ L → E.card = k0 - degree Rabs w) ∧ (w ∉ L → E = ∅) := by
    intro w
    by_cases hw : w ∈ L
    · have hwS : w ∉ S := fun h => hLW w hw (hSW w h)
      have hcard : k0 - degree Rabs w ≤ ((S.image fun s => ({s, w} : Finset V)) \ Rabs).card := by
        rw [card_sdiff, card_image_of_injOn (injOn_pair_left hwS), hScard]
        have : (Rabs ∩ S.image fun s => ({s, w} : Finset V)).card ≤ degree Rabs w := by
          refine card_le_card fun e he => ?_
          obtain ⟨heR, heI⟩ := mem_inter.1 he
          obtain ⟨s, -, rfl⟩ := mem_image.1 heI
          exact mem_filter.2 ⟨heR, mem_insert_of_mem (mem_singleton_self w)⟩
        omega
      obtain ⟨E, hEsub, hEcard⟩ := exists_subset_card_eq hcard
      exact ⟨E, hEsub, fun _ => hEcard, fun h => absurd hw h⟩
    · exact ⟨∅, empty_subset _, fun h => absurd h hw, fun _ => rfl⟩
  choose E hEsub hEcard hEempty using hE
  set R' := L.biUnion E with hR'_def
  have hR'mem : ∀ e ∈ R', ∃ s ∈ S, ∃ w ∈ L, e = {s, w} ∧ e ∈ E w ∧ e ∉ Rabs := by
    intro e he
    obtain ⟨w, hw, heE⟩ := mem_biUnion.1 he
    obtain ⟨heI, heR⟩ := mem_sdiff.1 (hEsub w heE)
    obtain ⟨s, hs, rfl⟩ := mem_image.1 heI
    exact ⟨s, hs, w, hw, rfl, heE, heR⟩
  have hR'G : R' ⊆ G \ Rabs := by
    intro e he
    obtain ⟨s, hs, w, hw, rfl, -, heR⟩ := hR'mem e he
    exact mem_sdiff.2 ⟨hSadj s hs w (fun h => hLW w hw (h ▸ hSW s hs)), heR⟩
  have hR'notW : ∀ e ∈ R', ¬ e ⊆ W := by
    intro e he hsub
    obtain ⟨s, -, w, hw, rfl, -, -⟩ := hR'mem e he
    exact hLW w hw (hsub (mem_insert_of_mem (mem_singleton_self w)))
  have hdegR'_L : ∀ w ∈ L, degree R' w = k0 - degree Rabs w := by
    intro w hw
    rw [← hEcard w hw]
    unfold degree
    congr 1
    ext e
    simp only [mem_filter]
    constructor
    · rintro ⟨he, hwe⟩
      obtain ⟨s, hs, w', hw', rfl, heE, -⟩ := hR'mem _ he
      rcases mem_insert.1 hwe with h | h
      · exact absurd (h ▸ hSW s hs) (hLW w hw)
      · rw [mem_singleton.1 h]
        exact heE
    · intro heE
      obtain ⟨heI, -⟩ := mem_sdiff.1 (hEsub w heE)
      obtain ⟨s, -, rfl⟩ := mem_image.1 heI
      exact ⟨mem_biUnion.2 ⟨w, hw, heE⟩, mem_insert_of_mem (mem_singleton_self w)⟩
  have hdegR'_W : ∀ v ∈ W, (degree R' v : ℝ) ≤ 10 * ε * n := by
    intro v hv
    have : degree R' v ≤ L.card := by
      refine (card_le_card (t := L.image fun w => ({v, w} : Finset V)) ?_).trans card_image_le
      intro e he
      obtain ⟨he, hve⟩ := mem_filter.1 he
      obtain ⟨s, -, w, hw, rfl, -, -⟩ := hR'mem _ he
      refine mem_image.2 ⟨w, hw, ?_⟩
      rcases mem_insert.1 hve with h | h
      · rw [h]
      · exact absurd (mem_singleton.1 h ▸ hv) (hLW w hw)
    have h' : (degree R' v : ℝ) ≤ L.card := by exact_mod_cast this
    linarith
  -- Claim 1: a factor of `G[W] - R_abs`
  set Hh := (G.filter fun e => e ⊆ W) \ Rabs with hHh_def
  have hHh2 : ∀ e ∈ Hh, e.card = 2 := fun e he =>
    hG2 e (filter_subset _ _ (mem_sdiff.1 he).1)
  have hHhW : ∀ e ∈ Hh, e ⊆ W := fun e he => by
    have h := (mem_sdiff.1 he).1
    exact (mem_filter.1 h).2
  have hHh_deg : ∀ w ∈ W, (1 - 3 * ρ) * n ≤ degree Hh w := by
    intro w hw
    have hcover : G.filter (fun e => w ∈ e) ⊆ Hh.filter (fun e => w ∈ e) ∪
        Rabs.filter (fun e => w ∈ e) ∪ L.image fun x => ({w, x} : Finset V) := by
      intro e he
      obtain ⟨heG, hwe⟩ := mem_filter.1 he
      simp only [mem_union, mem_filter, mem_image]
      by_cases heR : e ∈ Rabs
      · exact Or.inl (Or.inr ⟨heR, hwe⟩)
      by_cases heW : e ⊆ W
      · exact Or.inl (Or.inl ⟨mem_sdiff.2 ⟨mem_filter.2 ⟨heG, heW⟩, heR⟩, hwe⟩)
      · right
        obtain ⟨y, -, rfl⟩ := exists_eq_pair_of_card_eq_two (hG2 e heG) hwe
        refine ⟨y, mem_sdiff.2 ⟨mem_univ _, fun hy => heW ?_⟩, rfl⟩
        intro x hx
        rcases mem_insert.1 hx with h | h
        · exact h ▸ hw
        · exact mem_singleton.1 h ▸ hy
    have h1 : degree G w ≤ degree Hh w + degree Rabs w + L.card :=
      (card_le_card hcover).trans ((card_union_le _ _).trans
        (add_le_add (card_union_le _ _) card_image_le))
    have h1' : (degree G w : ℝ) ≤ degree Hh w + degree Rabs w + L.card := by exact_mod_cast h1
    have hwdeg : (1 - c) * n ≤ degree G w := mem_highDeg.1 hw
    have := hRabs_up w
    have hcn : c * n ≤ ρ * n := mul_le_mul_of_nonneg_right hcρ hnpos.le
    have hερ : 10 * ε * n ≤ ρ / 2 * n := by
      have : 10 * ε ≤ ρ / 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hnpos.le
    have hξρn : ξ * n ≤ ρ * n := mul_le_mul_of_nonneg_right hξρ hnpos.le
    nlinarith
  set f : V → ℕ := fun w =>
    ⌊ρ * degree G w + ξ * n - degree Rabs w - degree R' w⌋₊ with hf_def
  have hx_lo : ∀ w ∈ W, ρ * n / 4 + 1 ≤ ρ * degree G w + ξ * n - degree Rabs w - degree R' w := by
    intro w hw
    have hwdeg : (1 - c) * n ≤ degree G w := mem_highDeg.1 hw
    have h1 : ρ * ((1 - c) * n) ≤ ρ * degree G w := mul_le_mul_of_nonneg_left hwdeg hρ0.le
    have h2 : ρ * ((1 - c) * n) = ρ * n - 20 * ε * n := by rw [← hρc]; ring
    have := hRabs_up w
    have := hdegR'_W w hw
    have h3 : 30 * ε * n ≤ ρ / 8 * n := by
      have : 30 * ε ≤ ρ / 8 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hnpos.le
    nlinarith
  have hf : ∀ w ∈ W, ρ * n / 4 ≤ f w ∧ (f w : ℝ) ≤ 2 * ρ * n := by
    intro w hw
    have hx := hx_lo w hw
    have hlt := Nat.lt_floor_add_one (ρ * degree G w + ξ * n - degree Rabs w - degree R' w)
    have hle := Nat.floor_le (a := ρ * degree G w + ξ * n - degree Rabs w - degree R' w)
      (by nlinarith)
    have hdG := hdG_le w
    have h0 : (0 : ℝ) ≤ degree Rabs w := Nat.cast_nonneg _
    have h0' : (0 : ℝ) ≤ degree R' w := Nat.cast_nonneg _
    have hρdG : ρ * degree G w ≤ ρ * n := mul_le_mul_of_nonneg_left hdG hρ0.le
    have hξρn : ξ * n ≤ ρ * n := mul_le_mul_of_nonneg_right hξρ hnpos.le
    refine ⟨?_, ?_⟩
    · show ρ * n / 4 ≤ (f w : ℝ)
      simp only [hf_def]
      linarith
    · simp only [hf_def]
      linarith
  obtain ⟨F, hFHh, hFdeg⟩ := exists_factor_of_minDegree (n := n) hρ0 hρ1 Hh hHh2 W hHhW
    (card_le_univ _) hHh_deg f hf
  -- the reservoir `R_reg = R' ∪ F`
  have hFG : F ⊆ G \ Rabs := fun e he => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 (hFHh he)
    exact mem_sdiff.2 ⟨filter_subset _ _ h1, h2⟩
  have hFW : ∀ e ∈ F, e ⊆ W := fun e he => hHhW e (hFHh he)
  have hdisj1 : Disjoint Rabs (R' ∪ F) := by
    rw [disjoint_union_right]
    exact ⟨disjoint_right.2 fun e he => (mem_sdiff.1 (hR'G he)).2,
      disjoint_right.2 fun e he => (mem_sdiff.1 (hFG he)).2⟩
  have hdisj2 : Disjoint R' F :=
    disjoint_left.2 fun e he heF => hR'notW e he (hFW e heF)
  have hdeg : ∀ v, degree (Rabs ∪ (R' ∪ F)) v = degree Rabs v + degree R' v + degree F v := by
    intro v
    rw [degree_union_of_disjoint hdisj1, degree_union_of_disjoint hdisj2, add_assoc]
  -- degrees on `W`
  have hW_bounds : ∀ v ∈ W,
      ρ * degree G v + ξ * n - 2 ≤ (degree (Rabs ∪ (R' ∪ F)) v : ℝ) ∧
      (degree (Rabs ∪ (R' ∪ F)) v : ℝ) ≤ ρ * degree G v + ξ * n := by
    intro v hv
    have hx := hx_lo v hv
    have hlt := Nat.lt_floor_add_one (ρ * degree G v + ξ * n - degree Rabs v - degree R' v)
    have hle := Nat.floor_le (a := ρ * degree G v + ξ * n - degree Rabs v - degree R' v)
      (by nlinarith)
    obtain ⟨hF1, hF2⟩ := hFdeg v hv
    have hF1' : (degree F v : ℝ) ≤ f v := by exact_mod_cast hF1
    have hF2' : (f v : ℝ) ≤ degree F v + 1 := by exact_mod_cast hF2
    simp only [hf_def] at hF1' hF2'
    rw [hdeg]
    push_cast
    constructor <;> linarith
  refine ⟨R' ∪ F, hRabs, union_subset hR'G hFG, ?_, ?_⟩
  · intro v hv
    obtain ⟨h1, h2⟩ := hW_bounds v (hUW hv)
    rw [abs_le]
    constructor <;> linarith
  · intro w hw
    have hwdeg : (degree G w : ℝ) < (1 - ε) * n := by
      have := hw
      rw [nearFullVerts, mem_highDeg, not_le] at this
      exact this
    have hρdG : ρ * degree G w ≤ ρ * ((1 - ε) * n) :=
      mul_le_mul_of_nonneg_left hwdeg.le hρ0.le
    have hρε : 0 ≤ ρ * ε * n := by positivity
    by_cases hwW : w ∈ W
    · obtain ⟨h1, h2⟩ := hW_bounds w hwW
      have hwW' : (1 - c) * n ≤ degree G w := mem_highDeg.1 hwW
      have h3 : ρ * ((1 - c) * n) ≤ ρ * degree G w := mul_le_mul_of_nonneg_left hwW' hρ0.le
      have h4 : ρ * ((1 - c) * n) = (ρ - 20 * ε) * n := by rw [← hρc]; ring
      refine ⟨max_le (by linarith) (by linarith), by linarith⟩
    · have hwL : w ∈ L := mem_sdiff.2 ⟨mem_univ _, hwW⟩
      have hF0 : degree F w = 0 := by
        unfold degree
        rw [card_eq_zero, filter_eq_empty_iff]
        intro e he hwe
        exact hwW (hFW e he hwe)
      have hwdeg' : (degree G w : ℝ) < (1 - c) * n := by
        have := hwW
        rw [hW_def, mem_highDeg, not_le] at this
        exact this
      have h3 : ρ * degree G w ≤ ρ * ((1 - c) * n) :=
        mul_le_mul_of_nonneg_left hwdeg'.le hρ0.le
      have h4 : ρ * ((1 - c) * n) = (ρ - 20 * ε) * n := by rw [← hρc]; ring
      rw [hdeg, hF0, add_zero, hdegR'_L w hwL]
      have := hRabs_up w
      have hρεn : ρ * (ε * n) ≤ 1 / 45 * (ε * n) :=
        mul_le_mul_of_nonneg_right hρ1 (by positivity)
      have hεn' : 19 ≤ 20 * ε * n - ρ * ε * n := by linarith
      have hε2 : ρ * n * ε ≤ ρ * n * (1 / 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      rcases le_total (degree Rabs w) k0 with hk | hk
      · rw [Nat.add_sub_cancel' hk]
        refine ⟨max_le (by linarith) hk0_ge, by linarith⟩
      · rw [Nat.sub_eq_zero_of_le hk, add_zero]
        have hk' : (k0 : ℝ) ≤ degree Rabs w := by exact_mod_cast hk
        refine ⟨max_le (by linarith) (by linarith), by linarith⟩

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Lemma 10.4.** The existence of a regularising reservoir. For
all sufficiently small $\rho > 0$, then all sufficiently small $\varepsilon > 0$ (depending on
$\rho$), then all sufficiently small $\xi > 0$ (depending on $\rho, \varepsilon$), and all
sufficiently large $n$ (depending on all three), the following holds; this is the paper's hierarchy
$0 < 1/n_0 \ll \xi \ll \varepsilon \ll \rho \ll 1$. Let $V$ be a finite vertex set with $n = |V|$,
let $H$ be a linear hypergraph on $V$ (a set of subsets of $V$, any two distinct ones sharing at
most one vertex) and let $\mathcal V$ be a family of subsets of $V$ with
$|\mathcal V| \le n^{\log n}$ ($\log$ the natural logarithm) and $V \in \mathcal V$. Let
$G = H^{(2)}$ be the set of edges of $H$ with exactly two vertices,
$U = \{v : d_G(v) \ge (1 - \varepsilon) n\}$ and $G'$ the set of edges of $G$ that meet $U$. Assume
that $H$ is $(\rho, \varepsilon)$-full and let $R_{\mathrm{abs}}$ be a
$(\rho/2, \xi, \xi, \varepsilon)$-absorber for $\mathcal V$. Then there is a $(\rho, \xi,
\varepsilon, R_{\mathrm{abs}}, \mathcal V)$-regularising reservoir $R_{\mathrm{reg}}$; in particular
$R_{\mathrm{reg}} \subseteq G \setminus R_{\mathrm{abs}}$.

$H$ is $(\rho, \varepsilon)$-full (Definition 2.2) when at least $(1 - 10\varepsilon) n$ vertices
$u$ have $d_G(u) \ge (1 - \varepsilon) n$ and at least $(\rho - 15\varepsilon) n$ vertices $v$ have
$d_G(v) = n - 1$. Given a $(\rho/2, \xi, \xi, \varepsilon)$-absorber $R_{\mathrm{abs}}$ for
$\mathcal V$, a set $R_{\mathrm{reg}}$ is a $(\rho, \xi, \varepsilon, R_{\mathrm{abs}}, \mathcal
V)$-regularising reservoir (Definition 10.1) when $R_{\mathrm{reg}} \subseteq G \setminus
R_{\mathrm{abs}}$ and $R_{\mathrm{res}} = R_{\mathrm{abs}} \cup R_{\mathrm{reg}}$ satisfies (R1)
$\bigl|d_{R_{\mathrm{res}}}(v) - \rho\, d_G(v)\bigr| \le \xi n$ for every $v \in U$ and (R2)
$\max(\rho\, d_G(w), (\rho - 20\varepsilon) n) \le d_{R_{\mathrm{res}}}(w) \le \rho (1 -
\varepsilon) n + \xi n$ for every vertex $w \notin U$. A $(\rho, \gamma, \xi, \varepsilon)$-absorber
for a family $\mathcal V$ of subsets of $V$ (Definition 7.2) is a set $R \subseteq G'$ that is
$(\rho, \gamma, G')$-typical with respect to $\mathcal V$ and upper $(\rho, \xi, G')$-regular
(Definition 7.1).

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 10.4)][kang2023efl]. -/
theorem lemma_10_4 : Lemma104Statement := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 45 by norm_num)] with ρ hρ
  obtain ⟨hρ0, hρ1⟩ := hρ
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ρ ^ 2 / 240 by positivity)] with ε hε
  obtain ⟨hε0, hερ⟩ := hε
  filter_upwards [Ioo_mem_nhdsGT hρ0] with ξ hξ
  obtain ⟨hξ0, hξρ⟩ := hξ
  filter_upwards [eventually_ge_atTop ⌈1 / ε + 2 / ξ + 8 / ρ⌉₊] with n hn V _ _ hV H _ hfull
    𝒱 _ h𝒱 Rabs hRabs
  subst hV
  have hn' : 1 / ε + 2 / ξ + 8 / ρ ≤ (Fintype.card V : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h1 : 0 < 1 / ε := by positivity
  have h2 : 0 < 2 / ξ := by positivity
  have h3 : 0 < 8 / ρ := by positivity
  exact exists_regularisingReservoir_of_bounds hρ0 hρ1.le hε0 hερ.le hξρ.le
    (by rw [← div_le_iff₀' hε0]; linarith) (by rw [← div_le_iff₀' hξ0]; linarith)
    (by rw [← div_le_iff₀' hρ0]; linarith) hfull h𝒱 hRabs

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
