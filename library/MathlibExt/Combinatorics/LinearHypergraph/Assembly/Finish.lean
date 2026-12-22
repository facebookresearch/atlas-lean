/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Assembly.CoreSteps
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Combinatorics.LinearHypergraph.Assembly.Basic
import MathlibExt.Combinatorics.LinearHypergraph.Assembly.Claim
import MathlibExt.Combinatorics.LinearHypergraph.Absorption
import MathlibExt.Combinatorics.LinearHypergraph.Reservoir
import MathlibExt.Combinatorics.SimpleGraph.ClassOneCorollary
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tools for Steps 1, 2 and 10 of the proof of the Erdős–Faber–Lovász theorem

Facts used in Steps 1, 2 and 10 of the proof of Theorem 1.1 in Section 11 of D. Y. Kang,
T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*,
Ann. of Math. 198 (2023), 537–618 (arXiv:2101.04698).

## Main results

* `card_famV_le_rpow`: $|\mathcal V| \le n^{\log n}$.
* `exists_coloring_of_edgeColorable_card`: a colouring with $|C|$ colours gives one with
  colours in $C$.
* `IsTypeAColoring.colorClass_eq_singleton`: in a Type A colouring, the colour class of a huge
  edge is that edge.
* `isLowerRegGraphOn_final`: (F2) the final graph of Type $A_2$ is lower regular.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- $2n + 2 \le n^{\log n}$ for $n \ge 8$. -/
private theorem two_mul_add_two_le_rpow_log {n : ℕ} (hn : 8 ≤ n) :
    (2 * n + 2 : ℝ) ≤ (n : ℝ) ^ Real.log n := by
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hexp : Real.exp 2 ≤ 8 := by
    have h := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h0 : 0 < Real.exp 1 := Real.exp_pos 1
    have h3 := mul_lt_mul'' h h h0.le h0.le
    rw [h2]
    norm_num at h3 ⊢
    linarith
  have hlog : (2 : ℝ) ≤ Real.log n := (Real.le_log_iff_exp_le hn0).2 (hexp.trans hn8)
  have h1 : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ Real.log n :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hlog
  have h2 : (n : ℝ) ^ (2 : ℝ) = n * n := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have h3 : (2 * n + 2 : ℝ) ≤ n * n := by nlinarith
  calc (2 * n + 2 : ℝ) ≤ n * n := h3
    _ = (n : ℝ) ^ (2 : ℝ) := h2.symm
    _ ≤ _ := h1

-- $|\mathcal V| \le n^{\log n}$ for $n \ge 8$.
theorem card_famV_le_rpow (H HL : Finset (Finset V)) (φ : Finset V → Fin (Fintype.card V))
    (ε : ℝ) (hn : 8 ≤ Fintype.card V) :
    ((famV H HL φ ε).card : ℝ) ≤ (Fintype.card V : ℝ) ^ Real.log (Fintype.card V) := by
  have h := card_famV_le H HL φ ε
  have h' : ((famV H HL φ ε).card : ℝ) ≤ 2 * Fintype.card V + 2 := by exact_mod_cast h
  exact h'.trans (two_mul_add_two_le_rpow_log hn)

omit [Fintype V] in
-- **Colours in a set.** If $G$ is $|C|$-edge-colourable, then $G$ has a proper edge colouring
-- with all colours in $C$.
theorem exists_coloring_of_edgeColorable_card {α : Type*}
    {G : Finset (Finset V)} (C : Finset α) (h : EdgeColorable G C.card) :
    ∃ χ : Finset V → α, IsProperEdgeColoring G χ ∧ ∀ e, χ e ∈ C := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun e => (C.equivFin.symm (c e)).1, fun e he f hf hef hint hχ => ?_,
    fun e => (C.equivFin.symm (c e)).2⟩
  exact hc e he f hf hef hint (C.equivFin.symm.injective (Subtype.ext hχ))

-- **Huge colour classes in Type A.** In a Type A colouring of $H$, the colour class of a huge
-- edge $e$ is $\{e\}$.
theorem IsTypeAColoring.colorClass_eq_singleton {H : Finset (Finset V)} {r₁ r₀ : ℕ}
    {β γ₁ σ : ℝ} {c : Finset V → Fin (Fintype.card V)} (hc : IsTypeAColoring H r₁ r₀ β γ₁ σ c)
    {e : Finset V} (he : e ∈ hugeEdges H β) : colorClass H c (c e) = {e} := by
  ext f
  rw [mem_colorClass, Finset.mem_singleton]
  constructor
  · rintro ⟨hf, hfe⟩
    by_contra hne
    exact hc.2.2.1 e he f hf hne hfe
  · rintro rfl
    exact ⟨hugeEdges_subset he, rfl⟩

/-- **Neighbours in the graph part.** If $d_G(t) \ge (1 - \varepsilon) n$, then $t$ has at least
$|S| - \varepsilon n$ neighbours in $S$. -/
private theorem le_card_filter_nbr {G : Finset (Finset V)} (hG : ∀ e ∈ G, e.card = 2) {ε : ℝ}
    {t : V}
    (ht : (1 - ε) * Fintype.card V ≤ (degree G t : ℝ)) (S : Finset V) :
    (S.card : ℝ) - ε * Fintype.card V ≤ (S.filter fun s => ({s, t} : Finset V) ∈ G).card := by
  have h1 : degree G t = (nbr G t).card := degree_eq_card_nbr hG t
  have h2 : (S.filter fun s => ({s, t} : Finset V) ∈ G) = nbr G t ∩ S := by
    ext s
    simp [nbr, and_comm]
  rw [h2]
  have := sub_le_card_inter (N := nbr G t) (a := (1 - ε) * Fintype.card V)
    (by rw [← h1]; exact ht) S
  linarith

/-- **$e_{G'}(S, T)$ inside $U$.** If every vertex of $T$ has degree at least
$(1 - \varepsilon) n$ in the graph $G$, and $G' \supseteq$ the edges of $G$ at $T$, then
$e_{G'}(S, T) \ge (|S| - \varepsilon n)|T|$. -/
private theorem le_eBetween_of_degree {G G' : Finset (Finset V)} (hG : ∀ e ∈ G, e.card = 2) {ε : ℝ}
    (S T : Finset V) (hT : ∀ t ∈ T, (1 - ε) * Fintype.card V ≤ (degree G t : ℝ))
    (hGG' : ∀ s t, t ∈ T → ({s, t} : Finset V) ∈ G → ({s, t} : Finset V) ∈ G') :
    ((S.card : ℝ) - ε * Fintype.card V) * T.card ≤ eBetween G' S T := by
  unfold eBetween
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := T)
    fun p hp => (Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).1).2]
  push_cast
  rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun t ht => ?_
  refine (le_card_filter_nbr hG (hT t ht) S).trans ?_
  have : (S.filter fun s => ({s, t} : Finset V) ∈ G).card ≤
      (((S ×ˢ T).filter fun p => ({p.1, p.2} : Finset V) ∈ G').filter fun p => p.2 = t).card := by
    refine Finset.card_le_card_of_injOn (fun s => (s, t)) (fun s hs => ?_)
      (fun s _ s' _ h => (Prod.mk.inj h).1)
    obtain ⟨hsS, hst⟩ := Finset.mem_filter.1 hs
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hsS, ht⟩,
      hGG' s t ht hst⟩, rfl⟩
  exact_mod_cast this

/-- **The final graph of Type $A_2$ is lower regular** (Kang–Kelly–Kühn–Methuku–Osthus, (F2)
in Step 8 of Section 11, regularity part). Let $V$ be a finite set with
$n = |V|$, let $H$ be a hypergraph on $V$, let $G = H^{(2)}$ be the graph formed by the edges of
$H$ with exactly two vertices, and let $\rho, \varepsilon, \xi, \alpha$ be real numbers with
$0 < \rho \le 1$, $0 < \varepsilon$, $200\sqrt\varepsilon \le 1$, $0 < \xi < 1$,
$0 < \alpha < 1$, $4(\xi + \sqrt\alpha) \le \sqrt\varepsilon$ and
$12(\xi + \sqrt\alpha) \le \rho$. Let $U = \{v \in V : d_G(v) \ge (1 - \varepsilon) n\}$ and let
$G'$ be the set of edges of $G$ with a vertex in $U$. For sets $G_0$ of subsets of $V$ and
$S, T \subseteq V$ write $e_{G_0}(S, T)$ for the number of pairs $(s, t) \in S \times T$ with
$\{s, t\} \in G_0$. Suppose that $|U| \ge (1 - 10\varepsilon) n$ and that
$R_{\mathrm{abs}} \subseteq G'$ is lower $(\rho/2, \xi, G')$-regular: for all disjoint
$S, T \subseteq V$ with $|S|, |T| \ge \xi n$,
$e_{G' \cap R_{\mathrm{abs}}}(S, T) \ge (\rho/2) e_{G'}(S, T) - \xi |S||T|$. Let $X$ and
$R_f$ be sets of subsets of $V$ with $R_{\mathrm{abs}} \setminus X \subseteq R_f$, such that
every vertex lies in at most $\alpha n$ members of $R_{\mathrm{abs}} \cap X$. Then $R_f$ is
lower $(\rho/4, 2\sqrt\varepsilon)$-regular on $V$: for all disjoint $S, T \subseteq V$ with
$|S|, |T| \ge 2\sqrt\varepsilon\, n$,
$e_{R_f}(S, T) \ge (\rho/4 - 2\sqrt\varepsilon)|S||T|$.

In the paper $R_f = R_{\mathrm{final}}$, $X$ is the set of reservoir edges used by the
matchings, and the regularity parameter is $\varepsilon^{1/3}$ in place of
$2\sqrt\varepsilon$; the degree part of (F2) is not part of this statement.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Section 11, Step 8, (F2))][kang2023efl]. -/
theorem isLowerRegGraphOn_final {H Rabs Rf X : Finset (Finset V)} {ρ ε ξ α : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε0 : 0 < ε) (hε1 : 200 * Real.sqrt ε ≤ 1)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (hsmall : 4 * (ξ + Real.sqrt α) ≤ Real.sqrt ε) (hρξ : 12 * (ξ + Real.sqrt α) ≤ ρ)
    (hU : (1 - 10 * ε) * Fintype.card V ≤ (nearFullVerts id H ε).card)
    (hRabs : Rabs ⊆ nearFullGraph id H ε)
    (hlow : IsLowerReg Rabs (nearFullGraph id H ε) (ρ / 2) ξ)
    (hsub : Rabs \ X ⊆ Rf)
    (hdeg : ∀ v, (degree (Rabs \ (Rabs \ X)) v : ℝ) ≤ α * Fintype.card V) :
    IsLowerRegGraphOn univ Rf (ρ / 4) (2 * Real.sqrt ε) := by
  classical
  set U := nearFullVerts id H ε with hUdef
  set G' := nearFullGraph id H ε with hG'
  set s := Real.sqrt ε with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hε0
  have hss : s * s = ε := Real.mul_self_sqrt hε0.le
  have hsa : 0 ≤ Real.sqrt α := Real.sqrt_nonneg α
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hε40 : ε ≤ 1 / 40000 := by nlinarith
  -- deleting a sparse set of edges
  have hlow' : IsLowerReg (Rabs \ X) G' (ρ / 2) (ξ + α ^ (1 / 2 : ℝ)) :=
    ((obs_9_4 α ⟨hα0, hα1⟩ ξ ⟨hξ0, hξ1⟩ (ρ / 2) ⟨by positivity, by linarith⟩ V).1 G' Rabs
      (Rabs \ X) hRabs hlow Finset.sdiff_subset hdeg)
  rw [← Real.sqrt_eq_rpow] at hlow'
  -- the graph inside `U`
  set GU := Rf.filter fun e => e ⊆ U with hGU
  have hεn : ε * Fintype.card V ≤ 1 / 40000 * Fintype.card V :=
    mul_le_mul_of_nonneg_right hε40 hn0
  have hUn : (Fintype.card V : ℝ) / 2 ≤ U.card := by linarith
  have hξα : ξ + Real.sqrt α ≤ s / 4 := by linarith
  have hξαρ : ξ + Real.sqrt α ≤ ρ / 12 := by linarith
  have hGUlow : IsLowerRegGraphOn U GU (ρ / 3) s := by
    intro S hSU T hTU hST hSc hTc
    have hsU : s * Fintype.card V / 2 ≤ s * U.card := by
      have := mul_le_mul_of_nonneg_left hUn hs0.le
      linarith
    have hSn : s * Fintype.card V / 2 ≤ S.card := hsU.trans hSc
    have hTn : s * Fintype.card V / 2 ≤ T.card := hsU.trans hTc
    have hξn : (ξ + Real.sqrt α) * Fintype.card V ≤ s / 4 * Fintype.card V :=
      mul_le_mul_of_nonneg_right hξα hn0
    have hsn0 : 0 ≤ s * Fintype.card V := by positivity
    have hS1 : (ξ + Real.sqrt α) * Fintype.card V ≤ S.card := by linarith
    have hT1 : (ξ + Real.sqrt α) * Fintype.card V ≤ T.card := by linarith
    have h1 := hlow' S T hST hS1 hT1
    have h2 : ((S.card : ℝ) - ε * Fintype.card V) * T.card ≤ eBetween G' S T := by
      refine le_eBetween_of_degree (G := twoEdges id H) card_of_mem_twoEdges S T
        (fun t ht => mem_highDeg.1 (hTU ht)) fun a t ht hat => ?_
      exact Finset.mem_filter.2 ⟨hat, ⟨t, Finset.mem_inter.2 ⟨by simp, hTU ht⟩⟩⟩
    have h3 : eBetween (G' ∩ (Rabs \ X)) S T ≤ eBetween GU S T := by
      unfold eBetween
      refine Finset.card_le_card fun p hp => ?_
      obtain ⟨hpST, hpG⟩ := Finset.mem_filter.1 hp
      obtain ⟨hpS, hpT⟩ := Finset.mem_product.1 hpST
      refine Finset.mem_filter.2 ⟨hpST, Finset.mem_filter.2 ⟨hsub (Finset.mem_inter.1 hpG).2, ?_⟩⟩
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hSU hpS
      · rw [Finset.mem_singleton] at hx; subst hx; exact hTU hpT
    have h3' : (eBetween (G' ∩ (Rabs \ X)) S T : ℝ) ≤ eBetween GU S T := by exact_mod_cast h3
    have hεeq : ε * Fintype.card V = s * (s * Fintype.card V) := by rw [← hss]; ring
    have hεS : ε * Fintype.card V ≤ 2 * s * S.card := by
      have := mul_le_mul_of_nonneg_left (show s * Fintype.card V ≤ 2 * S.card by linarith) hs0.le
      linarith
    have hT0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
    have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have hP : (0 : ℝ) ≤ S.card * T.card := mul_nonneg hS0 hT0
    have e1 : (1 - 2 * s) * S.card * T.card ≤ ((S.card : ℝ) - ε * Fintype.card V) * T.card := by
      have : (1 - 2 * s) * S.card ≤ (S.card : ℝ) - ε * Fintype.card V := by linarith
      exact mul_le_mul_of_nonneg_right this hT0
    have e2 : ρ / 2 * ((1 - 2 * s) * S.card * T.card) ≤
        ρ / 2 * (((S.card : ℝ) - ε * Fintype.card V) * T.card) :=
      mul_le_mul_of_nonneg_left e1 (by positivity)
    have e3 : 0 ≤ (ρ / 6 - (ξ + Real.sqrt α) + s * (1 - ρ)) * (S.card * T.card) :=
      mul_nonneg (by nlinarith) hP
    have h2' : ρ / 2 * (((S.card : ℝ) - ε * Fintype.card V) * T.card) ≤
        ρ / 2 * eBetween G' S T := mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  have hGUX : ∀ e ∈ GU, e ⊆ U := fun e he => (Finset.mem_filter.1 he).2
  have hGURf : GU ⊆ Rf := Finset.filter_subset _ _
  have hα' : 0 ≤ 20 * s := by positivity
  have hα'1 : 20 * s < 1 := by linarith
  have hcard : (Fintype.card V : ℝ) ≤ (1 + 20 * s * s) * U.card := by
    have h20 : 20 * s * s = 20 * ε := by rw [mul_assoc, hss]
    rw [h20]
    have h1 := mul_le_mul_of_nonneg_left hU (by positivity : (0 : ℝ) ≤ 1 + 20 * ε)
    have h2 : 0 ≤ ε * (10 - 200 * ε) * Fintype.card V :=
      mul_nonneg (mul_nonneg hε0.le (by linarith)) hn0
    nlinarith
  have hfin := hGUlow.univ_of_subset hGURf hα' hα'1 hs0.le (by positivity) hcard
  refine hfin.mono ?_ ?_
  · have h9 : (9 / 10 : ℝ) ≤ 1 - 20 * s := by linarith
    have h81 : (9 / 10 : ℝ) ^ 2 ≤ (1 - 20 * s) ^ 2 := pow_le_pow_left₀ (by norm_num) h9 2
    have := mul_le_mul_of_nonneg_left h81 (by positivity : (0 : ℝ) ≤ ρ / 3)
    nlinarith
  · rw [div_le_iff₀ (by linarith)]
    have := mul_nonneg hs0.le (by linarith : (0 : ℝ) ≤ 1 - 40 * s)
    nlinarith

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
