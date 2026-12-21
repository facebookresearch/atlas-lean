/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Assembly.Core
import MathlibExt.Combinatorics.LinearHypergraph.Assembly.Basic
import MathlibExt.Combinatorics.LinearHypergraph.Assembly.Claim
import MathlibExt.Combinatorics.LinearHypergraph.Assembly.Count

/-!
# The matchings of Steps 3–7 and the degree bounds of Step 9

Steps 3–9 of the proof of Theorem 1.1 in Section 11 of D. Y. Kang, T. Kelly, D. Kühn,
A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198
(2023), 537–618 (arXiv:2101.04698), common to the three cases of Step 1.

## Main results

* `exists_final`: from the data of Steps 1 and 2, either $H$ is $n$-edge-colourable (Lemma 7.12
  (b)), or there are a set $I$ of colours and matchings $M_c$, $c \in I$, such that
  $H_{\mathrm{final}} = H \setminus \bigcup_{c \in I} M_c$ consists of reservoir edges and of
  edges whose colour lies outside $I$, with the degree bounds UC1–UC4 for $|C_{\mathrm{final}}|
  = n - |I|$ colours, and the properties T1, T2, F1 and (11.15).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The arithmetic of Steps 3–9.** With $g = \sqrt\gamma$, the conditions of
`Consts.TypeGood`, $10^6 \le \beta\gamma n$, $D = \lfloor (1 - \rho)(n - 1) \rfloor$ and
$D' = \lfloor 10 g D \rfloor$, the inequalities used in Steps 3–9 hold. -/
private theorem core_arith {ρ ε γ g ξ β r₁ r₀ n D D' : ℝ} (hρ1 : ρ ≤ 1 / 10) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 100) (hγ0 : 0 < γ) (hg0 : 0 < g) (hgg : g * g = γ) (hgε : 100 * g ≤ ε)
    (hgρ : 24 * g ≤ ρ) (hgξ : 16 * (12 * g + ξ) ≤ ρ * ε) (hξ0 : 0 < ξ) (hξγ : 4 * ξ ≤ γ)
    (hβ0 : 0 < β) (hβγ : 2 * β ≤ γ) (hr₁β : r₁ ≤ β * r₀) (hr₀ρε : 8 ≤ ρ * ε * r₀)
    (hn : 10 ^ 6 ≤ β * γ * n) (hDle : D ≤ (1 - ρ) * (n - 1)) (hDge : (1 - ρ) * (n - 1) - 1 < D)
    (hD'le : D' ≤ 10 * g * D) (hD'ge : 10 * g * D - 1 < D') :
    0 < n ∧ 10 ^ 6 ≤ n ∧ 0 < r₀ ∧ γ ≤ g ∧ g ≤ 1 / 10000 ∧ 3 ≤ ε * n ∧ n / 2 ≤ D ∧ D ≤ n ∧
    γ * n + 8 / β + D + D' ≤ n ∧
    γ * n + 8 / β ≤ 3 / 2 * γ * n ∧
    ξ + 1 / n ≤ 10 * (3 / 2 * γ) ∧ ξ + 1 / n + 3 / 2 * γ ≤ 2 * γ ∧
    (3 / 2 * γ + ε) * n < (1 - ρ + 5 * ε) * n - 5 ∧
    D + 4 * ε * n ≤ (1 - ρ + 5 * ε) * n - 5 - 3 / 2 * γ * n ∧
    D + 2 * γ * n ≤ D + 4 * ε * n ∧
    (1 - ρ) * (β / 2 * n) + 2 ≤ 2 * β * D ∧
    β * n ≤ 2 * β * D ∧
    r₁ * (n / r₀) ≤ β * n ∧
    2 * γ * D ≤ 2 * γ * n ∧ 2 * γ + 2 * γ ≤ 4 * γ ∧ 4 * γ ≤ 10 * (10 * g) ∧
    10 * g * D / 2 ≤ D' ∧ β * n ≤ 10 * g * n / 2 ∧
    2 * γ * D ≤ (10 * g) ^ 2 * D / 20 ∧ β * n ≤ (10 * g) ^ 2 * D / 100 ∧
    (10 * g + ε) * n < 4 * ε * n ∧
    γ * n + 8 / β + D + D' ≤ (1 - ρ + 12 * g) * n ∧
    1 + 3 / 2 * γ * n + 2 * γ * D + D' ≤ 14 * g * n ∧
    ρ * (1 - ε) * n + ξ * n + n / r₀ + 1 + (1 - ρ + 12 * g) * n ≤ n := by
  have hg1 : g ≤ 1 / 10000 := by linarith
  have hγg : γ ≤ g := by
    calc γ = g * g := hgg.symm
      _ ≤ g * 1 := mul_le_mul_of_nonneg_left (by linarith) hg0.le
      _ = g := mul_one g
  have hβ1 : β ≤ 1 := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hn0 : 0 < n := by
    by_contra h
    have h' : n ≤ 0 := not_lt.1 h
    have : β * γ * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h'
    linarith
  have hβγ1 : β * γ ≤ 1 := by
    calc β * γ ≤ 1 * 1 := mul_le_mul hβ1 (by linarith) hγ0.le zero_le_one
      _ = 1 := by ring
  have hnR : 10 ^ 6 ≤ n := by
    have := mul_le_of_le_one_left hn0.le hβγ1
    linarith
  have hγn : 10 ^ 6 ≤ γ * n := by
    have := mul_le_of_le_one_left (by positivity : 0 ≤ γ * n) hβ1
    linarith
  have hβn : 10 ^ 6 ≤ β * n := by
    have := mul_le_of_le_one_left (by positivity : 0 ≤ β * n) (by linarith : γ ≤ 1)
    linarith
  have hγgn : γ * n ≤ g * n := mul_le_mul_of_nonneg_right hγg hn0.le
  have hgn : 10 ^ 6 ≤ g * n := by linarith
  have hβg : 8 / β ≤ g * n / 1000 := by
    rw [div_le_iff₀ hβ0]
    have : β * γ * n ≤ β * g * n := by
      have := mul_le_mul_of_nonneg_left hγgn hβ0.le
      linarith
    linarith
  have hβγ' : 8 / β ≤ γ * n / 1000 := by
    rw [div_le_iff₀ hβ0]
    linarith
  have hρε : 0 < ρ * ε := mul_pos hρ0 hε0
  have hr₀ : 0 < r₀ := by
    by_contra h
    have h' : r₀ ≤ 0 := not_lt.1 h
    have : ρ * ε * r₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρε.le h'
    linarith
  have hgεn : 100 * g * n ≤ ε * n := mul_le_mul_of_nonneg_right hgε hn0.le
  have hεn : 10 ^ 6 ≤ ε * n := by linarith
  have hρn10 : ρ * n ≤ n / 10 := by
    have := mul_le_mul_of_nonneg_right hρ1 hn0.le
    linarith
  have hεn1 : ε * n ≤ n / 100 := by
    have := mul_le_mul_of_nonneg_right hε1 hn0.le
    linarith
  have hρn0 : 0 ≤ ρ * n := by positivity
  have hDn2 : n / 2 ≤ D := by linarith
  have hDn : D ≤ n := by nlinarith
  have hD0 : 0 ≤ D := by linarith
  have hDρ : D ≤ n - ρ * n := by nlinarith
  have hD'0 : D' ≤ 10 * g * n := by
    have := mul_le_mul_of_nonneg_left hDn (by positivity : (0 : ℝ) ≤ 10 * g)
    linarith
  have h1n : 1 / n ≤ γ / 4 := by
    rw [div_le_iff₀ hn0]
    linarith
  have hrn : r₁ * (n / r₀) ≤ β * n := by
    rw [mul_div_assoc', div_le_iff₀ hr₀]
    have := mul_le_mul_of_nonneg_right hr₁β hn0.le
    linarith
  have hnr₀ : n / r₀ ≤ ρ * ε * n / 8 := by
    rw [div_le_iff₀ hr₀]
    have := mul_le_mul_of_nonneg_right hr₀ρε hn0.le
    linarith
  have hρgn : 24 * g * n ≤ ρ * n := mul_le_mul_of_nonneg_right hgρ hn0.le
  have hβD : β * n ≤ 2 * β * D := by
    have := mul_le_mul_of_nonneg_left hDn2 (by positivity : (0 : ℝ) ≤ 2 * β)
    linarith
  have hρβn : 0 ≤ ρ * β * n := by positivity
  have hγD2 : 2 * γ * D ≤ 2 * γ * n :=
    mul_le_mul_of_nonneg_left hDn (by positivity)
  have hgD : g * n ≤ 2 * g * D := by
    have := mul_le_mul_of_nonneg_left hDn2 (by positivity : (0 : ℝ) ≤ 2 * g)
    linarith
  have hγD : γ * n ≤ 2 * γ * D := by
    have := mul_le_mul_of_nonneg_left hDn2 (by positivity : (0 : ℝ) ≤ 2 * γ)
    linarith
  have hβγn : 2 * β * n ≤ γ * n := mul_le_mul_of_nonneg_right hβγ hn0.le
  have hsq : (10 * g) ^ 2 = 100 * γ := by rw [mul_pow, sq g, hgg]; norm_num
  have hγD0 : 0 ≤ γ * D := mul_nonneg hγ0.le hD0
  have hgξn : 16 * (12 * g + ξ) * n ≤ ρ * ε * n := mul_le_mul_of_nonneg_right hgξ hn0.le
  have hξn0 : 0 ≤ ξ * n := by positivity
  refine ⟨hn0, hnR, hr₀, hγg, hg1, by linarith, hDn2, hDn, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    hβD, hrn, hγD2, by linarith, by linarith, by linarith, by linarith,
    by rw [hsq]; linarith, by rw [hsq]; linarith, by linarith, by linarith, by linarith,
    by linarith⟩

set_option maxHeartbeats 4000000 in
-- one long construction (Steps 3-9)
-- **Steps 3–9 of the proof of Theorem 1.1.** Let $H$ be a linear hypergraph on $n$ vertices
-- with edges of size at least two, $\varphi$ a proper colouring of $H_{\mathrm{med}} \cup
-- H_{\mathrm{large}}$ into $[n]$ with the properties (ii), (iii) of Theorem 6.1 for the colour set
-- $C_{\mathrm{med}}$, whose huge colour classes meet $U$ in at most $\varepsilon n$ vertices and
-- are single edges when difficult, with at most one difficult huge colour; let $R_{\mathrm{abs}}
-- \subseteq R_{\mathrm{res}} \subseteq E(G)$ with $R_{\mathrm{abs}}$ a $(\rho_{\mathrm{abs}}, \xi,
-- \xi, \varepsilon)$-absorber for $\mathcal V$ and $d_{R_{\mathrm{res}}}(w) \le \rho(1 -
-- \varepsilon) n + \xi n$ off $U$; let `s'` be the output of Lemma 10.6 and $S \subseteq U$ satisfy
-- (11.4). Then $H$ is $n$-edge-colourable, or there are colours $I$ and matchings $M_c$,
-- $c \in I$, such that, with $H_{\mathrm{final}} = H \setminus \bigcup_{c \in I} M_c$ and
-- $k = n - |I|$: the medium and large edges of each $M_c$ have colour $c$; every edge of
-- $H_{\mathrm{final}}$ is in $R_{\mathrm{res}}$ or is a medium or
-- large edge with colour outside $I$ (F3); $d_{H_{\mathrm{final}}}(w) \le k$ for all $w$, and
-- $\le k - 1$ unless $d_H(w) = n - 1$ (UC1–UC3), and for all $w$ if $S \cap V^{(n-1)}(H) =
-- \emptyset$ or $|U| \le (1 - 10\varepsilon) n$ (UC4); at most $|I|$ vertices have degree $k$
-- (UC3); the colour classes outside $I$ consist of large non-huge edges covering at most $\beta n$
-- vertices (T2), and are empty if $\varphi$ uses at most $(1 - \rho)(n - 1) - 1$ colours (T1);
-- $|I| \le (1 - \rho + 12\sqrt\gamma) n$ (F1); and every vertex lies in at most
-- $14\sqrt\gamma\, n$ edges of $R_{\mathrm{res}}$ used by the matchings ((11.15)).
theorem exists_final (K : Consts) (t : TypeParams) (ht : K.TypeGood t) (hr₁ : 3 ≤ K.r₁)
    (hξ0 : 0 < K.ξ) (hβ0 : 0 < K.β) (hI : K.TypeInst t (Fintype.card V))
    (h712 : Lemma712At K.β (Fintype.card V)) (h22 : Eq22At (K.β / 4) (Fintype.card V))
    (hn : 10 ^ 6 ≤ K.β * t.γ * Fintype.card V)
    (H : Finset (Finset V)) (hH : IsLinear H) (h2 : ∀ e ∈ H, 2 ≤ e.card)
    (φ : Finset V → Fin (Fintype.card V)) (hφ : IsProperEdgeColoring (largerEdges H K.r₁) φ)
    (Cmed : Finset (Fin (Fintype.card V)))
    (hCmed : (Cmed.card : ℝ) ≤ t.γ * Fintype.card V)
    (hmed : ∀ e ∈ mediumEdges (largerEdges H K.r₁) K.r₁ K.r₀, φ e ∈ Cmed)
    (hmedcov : ∀ i ∈ Cmed, ((covered id (colorClass (largerEdges H K.r₁) φ i)).card : ℝ) ≤
      t.γ * Fintype.card V)
    (hrest : ∀ i ∉ Cmed, (∀ e ∈ hugeEdges (largerEdges H K.r₁) K.β, φ e ≠ i) →
      ((covered id (colorClass (largerEdges H K.r₁) φ i)).card : ℝ) ≤ K.β * Fintype.card V)
    (hhugeU : ∀ e ∈ hugeEdges (largerEdges H K.r₁) K.β,
      ((covered id (colorClass (largerEdges H K.r₁) φ (φ e)) ∩ nearFullVerts id H t.ε).card :
        ℝ) ≤ t.ε * Fintype.card V)
    (hdiff : ∀ e ∈ hugeEdges (largerEdges H K.r₁) K.β,
      IsDifficult id H t.ε (colorClass (largerEdges H K.r₁) φ (φ e)) →
        colorClass (largerEdges H K.r₁) φ (φ e) = {e})
    (hdiff1 : ∀ e ∈ hugeEdges (largerEdges H K.r₁) K.β, ∀ f ∈ hugeEdges (largerEdges H K.r₁) K.β,
      IsDifficult id H t.ε (colorClass (largerEdges H K.r₁) φ (φ e)) →
      IsDifficult id H t.ε (colorClass (largerEdges H K.r₁) φ (φ f)) → φ e = φ f)
    (Rres Rabs : Finset (Finset V)) (hRres : Rres ⊆ twoEdges id H) (hRabs : Rabs ⊆ Rres)
    (habs : IsAbsorber id H (famV H (largerEdges H K.r₁) φ t.ε) Rabs t.ρa K.ξ K.ξ t.ε)
    (hRup : ∀ w ∉ nearFullVerts id H t.ε,
      (degree Rres w : ℝ) ≤ t.ρ * (1 - t.ε) * Fintype.card V + K.ξ * Fintype.card V)
    (s' : Finset (Finset V ⊕ (V × ℕ))) (hs' : s' ⊆ regIndex H)
    (hs'1 : ∀ e, Sum.inl e ∈ s' ↔ e ∈ smallEdges H K.r₁ ∧ e ∉ Rres)
    (hs'2 : ∀ w, |(mdegree regEdge s' w : ℝ) - (1 - t.ρ) * (Fintype.card V - 1)| ≤
      (1 - t.ρ) * (K.β / 2 * Fintype.card V))
    (S : Finset V) (hSU : S ⊆ nearFullVerts id H t.ε)
    (hS : (1 - 10 * t.ε) * Fintype.card V < (nearFullVerts id H t.ε).card →
      (1 - t.ρ + 5 * t.ε) * Fintype.card V ≤ S.card) :
    EdgeColorable H (Fintype.card V) ∨
      ∃ (I : Finset (Fin (Fintype.card V))) (M : Fin (Fintype.card V) → Finset (Finset V)),
        (∀ c ∈ I, IsMatchingFam id (M c)) ∧
        (∀ c ∈ I, ∀ e ∈ M c, e ∈ largerEdges H K.r₁ → φ e = c) ∧
        (∀ e ∈ H \ I.biUnion M, e ∈ Rres ∨ (e ∈ largerEdges H K.r₁ ∧ φ e ∉ I)) ∧
        (∀ w, degree (H \ I.biUnion M) w + I.card ≤ Fintype.card V) ∧
        (∀ w, degree H w ≠ Fintype.card V - 1 →
          degree (H \ I.biUnion M) w + 1 + I.card ≤ Fintype.card V) ∧
        ((Disjoint S (degEq H (Fintype.card V - 1)) ∨
            ((nearFullVerts id H t.ε).card : ℝ) ≤ (1 - 10 * t.ε) * Fintype.card V) →
          ∀ w, degree (H \ I.biUnion M) w + 1 + I.card ≤ Fintype.card V) ∧
        (univ.filter fun w => Fintype.card V ≤ degree (H \ I.biUnion M) w + I.card).card ≤
          I.card ∧
        (∀ c ∉ I, colorClass (largerEdges H K.r₁) φ c ⊆
            largeEdges (largerEdges H K.r₁) K.r₀ \ hugeEdges (largerEdges H K.r₁) K.β ∧
          ((covered id (colorClass (largerEdges H K.r₁) φ c)).card : ℝ) ≤
            K.β * Fintype.card V) ∧
        ((((largerEdges H K.r₁).image φ).card : ℝ) ≤ (1 - t.ρ) * (Fintype.card V - 1) - 1 →
          ∀ c ∉ I, colorClass (largerEdges H K.r₁) φ c = ∅) ∧
        ((I.card : ℝ) ≤ (1 - t.ρ + 12 * Real.sqrt t.γ) * Fintype.card V) ∧
        (∀ w, (degree (Rres ∩ I.biUnion M) w : ℝ) ≤ 14 * Real.sqrt t.γ * Fintype.card V) := by
  classical
  obtain ⟨hρa0, hρaρ, hρ1, hε0, hε1, hγ0, hgε, hgρ, hgξ, hξγ, hβγ, hr₁β, hr₀ρε⟩ := ht
  obtain ⟨h711, h82, h83⟩ := hI
  set HL := largerEdges H K.r₁ with hHL
  set U := nearFullVerts id H t.ε with hU
  set 𝒱 := famV H HL φ t.ε with h𝒱
  set cls := colorClass HL φ with hcls
  /- ## Arithmetic -/
  have hg0 : 0 < Real.sqrt t.γ := Real.sqrt_pos.2 hγ0
  have hgg : Real.sqrt t.γ * Real.sqrt t.γ = t.γ := Real.mul_self_sqrt hγ0.le
  have hn1 : (1 : ℝ) ≤ Fintype.card V := by
    by_contra h
    have h' : (Fintype.card V : ℝ) ≤ 1 := (not_le.1 h).le
    have hg1 : Real.sqrt t.γ ≤ 1 := by linarith
    have hγ1 : t.γ ≤ 1 := by
      calc t.γ = Real.sqrt t.γ * Real.sqrt t.γ := hgg.symm
        _ ≤ 1 * 1 := mul_le_mul hg1 hg1 hg0.le zero_le_one
        _ = 1 := by ring
    have hβγ1 : K.β * t.γ ≤ 1 := by
      calc K.β * t.γ ≤ 1 * 1 := mul_le_mul (by linarith) hγ1 hγ0.le zero_le_one
        _ = 1 := by ring
    have : K.β * t.γ * Fintype.card V ≤ 1 := by
      calc K.β * t.γ * Fintype.card V ≤ 1 * 1 :=
            mul_le_mul hβγ1 h' (Nat.cast_nonneg _) zero_le_one
        _ = 1 := by ring
    linarith
  have hD0 : 0 ≤ (1 - t.ρ) * ((Fintype.card V : ℝ) - 1) :=
    mul_nonneg (by linarith) (by linarith)
  set D := ⌊(1 - t.ρ) * ((Fintype.card V : ℝ) - 1)⌋₊ with hD
  set D' := ⌊10 * Real.sqrt t.γ * D⌋₊ with hD'
  have hDle : (D : ℝ) ≤ (1 - t.ρ) * ((Fintype.card V : ℝ) - 1) := Nat.floor_le hD0
  have hDge : (1 - t.ρ) * ((Fintype.card V : ℝ) - 1) - 1 < D := Nat.sub_one_lt_floor _
  have hD'le : (D' : ℝ) ≤ 10 * Real.sqrt t.γ * D := Nat.floor_le (by positivity)
  have hD'ge : 10 * Real.sqrt t.γ * D - 1 < D' := Nat.sub_one_lt_floor _
  obtain ⟨hn0, hnR, hr₀, hγg, hg1, hεn3, hDn2, hDn, A1, A2, A3, A3', A4, A5, A5', A6, A7, A8,
    A9, A9', A9'', A10, A11, A12, A13, A14, A15, A16, A17⟩ :=
    core_arith (r₁ := K.r₁) (r₀ := K.r₀) hρ1 hε0 hε1 hγ0 hg0 hgg hgε hgρ hgξ hξ0 hξγ hβ0 hβγ
      hr₁β hr₀ρε hn hDle hDge hD'le hD'ge
  have hDn' : D ≤ Fintype.card V := by exact_mod_cast hDn
  have hD23 : (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) ≤ D := by
    have hcube : ((Fintype.card V : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = Fintype.card V := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    have hsq : (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) =
        ((Fintype.card V : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    have ha0 : 0 ≤ (Fintype.card V : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hn0.le _
    have ha2 : 2 ≤ (Fintype.card V : ℝ) ^ (1 / 3 : ℝ) := by
      by_contra h
      have h' := not_le.1 h
      have : ((Fintype.card V : ℝ) ^ (1 / 3 : ℝ)) ^ 3 < 8 := by
        have := pow_lt_pow_left₀ h' ha0 (by norm_num : (3 : ℕ) ≠ 0)
        linarith
      linarith
    rw [hsq]
    have : ((Fintype.card V : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * 2 ≤
        ((Fintype.card V : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left ha2 (by positivity)
    linarith
  have hr₁R : (3 : ℝ) ≤ K.r₁ := by exact_mod_cast hr₁
  have hγn0 : 0 ≤ t.γ * (Fintype.card V : ℝ) := by positivity
  /- ## Colour classes -/
  have hHLH : HL ⊆ H := largerEdges_subset
  have hHLlin : IsLinear HL := hH.mono hHLH
  have hclsH : ∀ c, cls c ⊆ H := fun c e he => hHLH (mem_colorClass.1 he).1
  have hclsM : ∀ c, IsMatchingFam id (cls c) :=
    IsProperEdgeColoring.isMatchingFam_colorClass hφ
  have hclsd : ∀ c d, c ≠ d → Disjoint (cls c) (cls d) := fun c d h => disjoint_colorClass h
  have hclsbig : ∀ c, ∀ e ∈ cls c, K.r₁ < e.card := fun c e he =>
    (Finset.mem_filter.1 (mem_colorClass.1 he).1).2
  have hG2 : ∀ e ∈ twoEdges id H, e.card = 2 := card_of_mem_twoEdges
  set hugeCols := (hugeEdges HL K.β).image φ with hhugeCols
  set Cd := (hugeCols \ Cmed).filter fun c => IsDifficult id H t.ε (cls c) with hCd
  set B := Cmed ∪ hugeCols with hB
  set Chm := B \ Cd with hChm
  set L := (largeEdges HL K.r₀).image φ \ B with hL
  have hCdB : Cd ⊆ B := fun c hc =>
    Finset.mem_union.2 (Or.inr (Finset.mem_sdiff.1 (Finset.mem_filter.1 hc).1).1)
  have hhuge_card : ((hugeEdges HL K.β).card : ℝ) ≤ 8 / K.β := by
    have h := h22 V rfl HL hHLlin
    have hfeq : (HL.filter fun e => K.β / 4 * (Fintype.card V : ℝ) ≤ (e.card : ℝ)) =
        hugeEdges HL K.β := by
      unfold hugeEdges
      refine Finset.filter_congr fun e _ => ?_
      rw [show K.β / 4 * (Fintype.card V : ℝ) = K.β * Fintype.card V / 4 by ring]
    rw [hfeq] at h
    calc ((hugeEdges HL K.β).card : ℝ) ≤ 2 / (K.β / 4) := h
      _ = 8 / K.β := by field_simp; ring
  have hhugeCols_card : (hugeCols.card : ℝ) ≤ 8 / K.β := by
    have : hugeCols.card ≤ (hugeEdges HL K.β).card := Finset.card_image_le
    exact (by exact_mod_cast this : (hugeCols.card : ℝ) ≤ _).trans hhuge_card
  have hB_card : (B.card : ℝ) ≤ t.γ * Fintype.card V + 8 / K.β := by
    have h1 : B.card ≤ Cmed.card + hugeCols.card := Finset.card_union_le _ _
    have h2 : (B.card : ℝ) ≤ Cmed.card + hugeCols.card := by exact_mod_cast h1
    linarith
  have hCd1 : Cd.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨ha1, hda⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb1, hdb⟩ := Finset.mem_filter.1 hb
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 ha1).1
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hb1).1
    exact hdiff1 e he f hf hda hdb
  have hCd_single : ∀ c ∈ Cd, ∃ e ∈ H, K.β * Fintype.card V / 4 ≤ (e.card : ℝ) ∧
      cls c = {e} := by
    intro c hc
    obtain ⟨hc1, hdc⟩ := Finset.mem_filter.1 hc
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hc1).1
    exact ⟨e, hHLH (Finset.mem_filter.1 he).1, (Finset.mem_filter.1 he).2, hdiff e he hdc⟩
  have hcls_large : ∀ c ∉ Cmed, cls c ⊆ largeEdges HL K.r₀ := by
    intro c hc e he
    obtain ⟨heHL, rfl⟩ := mem_colorClass.1 he
    refine Finset.mem_filter.2 ⟨heHL, ?_⟩
    by_contra hle
    exact hc (hmed e (Finset.mem_filter.2 ⟨heHL, (Finset.mem_filter.1 heHL).2, not_lt.1 hle⟩))
  have hcls_rest : ∀ c ∉ B, ((covered id (cls c)).card : ℝ) ≤ K.β * Fintype.card V := by
    intro c hc
    refine hrest c (fun h => hc (Finset.mem_union.2 (Or.inl h))) fun e he hce => hc ?_
    exact Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨e, he, hce⟩))
  -- a colour class meets few vertices' worth of large edges
  have hmeet_large : ∀ C : Finset (Fin (Fintype.card V)), (∀ c ∈ C, c ∉ Cmed) →
      ∀ e : Finset V, e.card ≤ K.r₁ →
      ((C.filter fun c => (e ∩ covered id (cls c)).Nonempty).card : ℝ) ≤
        K.β * Fintype.card V := by
    intro C hC e he
    have h1 := card_colours_meeting_le φ C (fun c hc => hcls_large c (hC c hc)) e
    have h2 := card_filter_inter_nonempty_le_sum_degree (largeEdges HL K.r₀) e
    have h3 : (∑ w ∈ e, (degree (largeEdges HL K.r₀) w : ℝ)) ≤
        e.card * (Fintype.card V / K.r₀) := by
      calc (∑ w ∈ e, (degree (largeEdges HL K.r₀) w : ℝ)) ≤
            ∑ _w ∈ e, (Fintype.card V / K.r₀ : ℝ) :=
            Finset.sum_le_sum fun w _ => hHLlin.degree_largeEdges_le (by exact_mod_cast hr₀) w
        _ = e.card * (Fintype.card V / K.r₀) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h4 : (e.card : ℝ) * (Fintype.card V / K.r₀) ≤ K.r₁ * (Fintype.card V / K.r₀) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast he) (by positivity)
    have h12 : ((C.filter fun c => (e ∩ covered id (cls c)).Nonempty).card : ℝ) ≤
        ∑ w ∈ e, (degree (largeEdges HL K.r₀) w : ℝ) := by
      exact_mod_cast h1.trans h2
    linarith
  /- ## Step 3 -/
  have hBD : B.card + D + D' ≤ Fintype.card V := by
    have : (B.card : ℝ) + D + D' ≤ Fintype.card V := by linarith
    exact_mod_cast this
  obtain ⟨Cm, Cb, hCmB, hCbB, hCmCb, hCmc, hCbc, hLCm⟩ :=
    exists_colourSets B L D D' (by simpa using hBD) Finset.sdiff_disjoint
  /- ## Step 4 -/
  rcases exists_difficultMatchings h712 hH h2 HL φ Cd hCd_single with hcol | ⟨Md, hMd⟩
  · exact Or.inl hcol
  refine Or.inr ?_
  have hMdm : ∀ c ∈ Cd, IsMatchingFam id (Md c) := fun c hc => (hMd c hc).2.1
  obtain ⟨Zd, hZd⟩ : ∃ Z, Z = Cd.biUnion Md := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ R, R = Rabs \ Zd := ⟨_, rfl⟩
  obtain ⟨S₁, hS₁⟩ : ∃ S', S' = S \ Cd.biUnion (fun c => degEq H (Fintype.card V - 2) \
      covered id (Md c)) := ⟨_, rfl⟩
  have hR₁res : R₁ ⊆ Rres := hR₁ ▸ (Finset.sdiff_subset.trans hRabs)
  have hR₁G : R₁ ⊆ twoEdges id H := hR₁res.trans hRres
  have hR₁Zd : ∀ e ∈ R₁, e ∉ Zd := fun e he => (Finset.mem_sdiff.1 (hR₁ ▸ he)).2
  have hρa1 : t.ρa ∈ Set.Ioo (0 : ℝ) 1 := ⟨hρa0, by linarith⟩
  have hξ1 : K.ξ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hξ0, by linarith⟩
  have hε01 : t.ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε0, by linarith⟩
  have hZddeg : ∀ v, degree Zd v ≤ 1 := fun v =>
    (hZd ▸ degree_biUnion_le_card Cd Md hMdm v).trans hCd1
  have habs₁ : IsAbsorber id H 𝒱 R₁ t.ρa (K.ξ + 1 / Fintype.card V) K.ξ t.ε := by
    refine IsAbsorber.of_subset_degree_le hρa1 hξ1 hξ1 hε01 hH habs
      (hR₁ ▸ Finset.sdiff_subset) fun v => ?_
    have h1 : degree (Rabs \ R₁) v ≤ degree Zd v := by
      refine degree_mono (fun e he => ?_) v
      rw [Finset.mem_sdiff, hR₁, Finset.mem_sdiff] at he
      by_contra h
      exact he.2 ⟨he.1, h⟩
    have : (degree (Rabs \ R₁) v : ℝ) ≤ 1 := by exact_mod_cast h1.trans (hZddeg v)
    rw [div_mul_cancel₀ (1 : ℝ) hn0.ne']
    exact this
  have hS₁S : S₁ ⊆ S := hS₁ ▸ Finset.sdiff_subset
  have hS₁U : S₁ ⊆ U := hS₁S.trans hSU
  have hS₁card : (S.card : ℝ) ≤ S₁.card + 5 := by
    have h1 : (Cd.biUnion fun c => degEq H (Fintype.card V - 2) \ covered id (Md c)).card ≤ 5 := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ c ∈ Cd, (degEq H (Fintype.card V - 2) \ covered id (Md c)).card ≤ ∑ _c ∈ Cd, 5 :=
            Finset.sum_le_sum fun c hc => (hMd c hc).2.2.2.2.2
        _ = 5 * Cd.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 5 := by omega
    have h2 := Finset.card_le_card_sdiff_add_card (s := S)
      (t := Cd.biUnion fun c => degEq H (Fintype.card V - 2) \ covered id (Md c))
    rw [← hS₁] at h2
    have : S.card ≤ S₁.card + 5 := by omega
    exact_mod_cast this
  /- ## Step 5 -/
  have hChm_card : (Chm.card : ℝ) ≤ 3 / 2 * t.γ * Fintype.card V := by
    have : Chm.card ≤ B.card := Finset.card_le_card Finset.sdiff_subset
    have : (Chm.card : ℝ) ≤ B.card := by exact_mod_cast this
    linarith
  have habs₁' : IsAbsorber id H 𝒱 R₁ t.ρa (10 * (3 / 2 * t.γ)) K.ξ t.ε :=
    habs₁.mono_gamma A3
  have hbase : ∀ c, AbsorbableBase id H (cls c) R₁ S₁ 𝒱 t.ρa t.ε (3 / 2 * t.γ) K.ξ := by
    intro c
    refine ⟨hS₁U, hR₁G, hclsH c, hclsM c, nearFullVerts_mem_famV _ _ _ _,
      univ_mem_famV _ _ _ _, habs₁', fun e he hR => ?_⟩
    have := hG2 e (hR₁G hR)
    have := hclsbig c e he
    omega
  have hS₁c : (1 - 10 * t.ε) * Fintype.card V < U.card →
      (3 / 2 * t.γ + t.ε) * Fintype.card V < (S₁.card : ℝ) := by
    intro h
    have := hS h
    linarith
  obtain ⟨Mhm, hMhm, hMhmd, hMhmPC, hMhmNPC⟩ := exists_hmMatchings h711 hH hR₁G hS₁U hS₁c Chm
    hChm_card cls (fun c _ => ⟨hclsH c, hclsM c⟩) (fun c _ d _ h => hclsd c d h) (fun c hc => by
      by_cases hcm : c ∈ Cmed
      · exact Or.inl ⟨𝒱, hbase c, (hmedcov c hcm).trans (by linarith)⟩
      · have hch : c ∈ hugeCols := by
          rcases Finset.mem_union.1 (Finset.mem_sdiff.1 hc).1 with h | h
          · exact absurd h hcm
          · exact h
        refine Or.inr ⟨⟨𝒱, hbase c, ?_, union_mem_famV _ _ _ _ c, sdiff_mem_famV _ _ _ _ c⟩,
          fun hdc => (Finset.mem_sdiff.1 hc).2
            (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hch, hcm⟩, hdc⟩)⟩
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hch
        exact hhugeU e he)
  -- coverage of `U` by the classes of `Chm`, in both cases
  have hNPCh : NearlyPerfectCoverageOn id Chm Mhm U S₁ := by
    by_cases h : (U.card : ℝ) ≤ (1 - 10 * t.ε) * Fintype.card V
    · exact (hMhmPC h).nearlyPerfectCoverageOn S₁
    · exact hMhmNPC (not_le.1 h)
  have hMhmm : ∀ c ∈ Chm, IsMatchingFam id (Mhm c) := fun c hc => (hMhm c hc).2.1
  obtain ⟨Zh, hZh⟩ : ∃ Z, Z = Chm.biUnion Mhm := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R, R = R₁ \ Zh := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S', S' = S₁ \ Chm.biUnion (fun c => U \ covered id (Mhm c)) :=
    ⟨_, rfl⟩
  have hR₂R₁ : R₂ ⊆ R₁ := hR₂ ▸ Finset.sdiff_subset
  have hR₂G : R₂ ⊆ twoEdges id H := hR₂R₁.trans hR₁G
  have hR₂res : R₂ ⊆ Rres := hR₂R₁.trans hR₁res
  have hR₂Zh : ∀ e ∈ R₂, e ∉ Zh := fun e he => (Finset.mem_sdiff.1 (hR₂ ▸ he)).2
  have hS₂S₁ : S₂ ⊆ S₁ := hS₂ ▸ Finset.sdiff_subset
  have hS₂U : S₂ ⊆ U := hS₂S₁.trans hS₁U
  have hξn1 : K.ξ + 1 / Fintype.card V ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have habs₂ : IsAbsorber id H 𝒱 R₂ t.ρa (2 * t.γ) K.ξ t.ε := by
    refine (IsAbsorber.of_subset_degree_le hρa1 hξn1 hξ1 hε01 hH habs₁ hR₂R₁
      (α := 3 / 2 * t.γ) fun v => ?_).mono_gamma A3'
    have h1 : degree (R₁ \ R₂) v ≤ degree Zh v := by
      refine degree_mono (fun e he => ?_) v
      rw [Finset.mem_sdiff, hR₂, Finset.mem_sdiff] at he
      by_contra h
      exact he.2 ⟨he.1, h⟩
    have h2 : degree Zh v ≤ Chm.card := hZh ▸ degree_biUnion_le_card Chm Mhm hMhmm v
    have : (degree (R₁ \ R₂) v : ℝ) ≤ Chm.card := by exact_mod_cast h1.trans h2
    linarith
  have hS₂card : (S₁.card : ℝ) ≤ S₂.card + Chm.card := by
    have h1 : (Chm.biUnion fun c => U \ covered id (Mhm c)).card ≤ Chm.card := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ c ∈ Chm, (U \ covered id (Mhm c)).card ≤ ∑ _c ∈ Chm, 1 :=
            Finset.sum_le_sum fun c hc => (hNPCh.2 c hc).1
        _ = Chm.card := by simp
    have h2 := Finset.card_le_card_sdiff_add_card (s := S₁)
      (t := Chm.biUnion fun c => U \ covered id (Mhm c))
    rw [← hS₂] at h2
    have : S₁.card ≤ S₂.card + Chm.card := by omega
    exact_mod_cast this
  /- ## Step 6 -/
  obtain ⟨sst, hsst⟩ : ∃ s, s = s' \ inlFam Zd := ⟨_, rfl⟩
  have hsst' : sst ⊆ s' := hsst ▸ Finset.sdiff_subset
  have hsstR : ∀ j ∈ sst, regEdge j ∉ R₂ ∧ (regEdge j).card ≤ K.r₁ := by
    intro j hj
    have hjs := hs' (hsst' hj)
    rcases j with e | p
    · obtain ⟨hes, heR⟩ := (hs'1 e).1 (hsst' hj)
      exact ⟨fun h => heR (hR₂res h), (Finset.mem_filter.1 hes).2⟩
    · refine ⟨fun h => ?_, ?_⟩
      · have := hG2 _ (hR₂G h)
        simp at this
      · simp only [regEdge_inr, Finset.card_singleton]
        omega
  have hsstdeg : ∀ w, |(mdegree regEdge sst w : ℝ) - D| ≤ 2 * K.β * D := by
    intro w
    have hle : mdegree regEdge sst w ≤ mdegree regEdge s' w :=
      Finset.card_le_card (Finset.filter_subset_filter _ hsst')
    have hge : mdegree regEdge s' w ≤ mdegree regEdge sst w + 1 := by
      unfold mdegree
      have hsub : s'.filter (fun i => w ∈ regEdge i) ⊆
          sst.filter (fun i => w ∈ regEdge i) ∪ (inlFam Zd).filter (fun i => w ∈ regEdge i) := by
        intro j hj
        rw [Finset.mem_filter] at hj
        by_cases hjZ : j ∈ inlFam Zd
        · exact Finset.mem_union.2 (Or.inr (Finset.mem_filter.2 ⟨hjZ, hj.2⟩))
        · exact Finset.mem_union.2 (Or.inl (Finset.mem_filter.2
            ⟨hsst ▸ Finset.mem_sdiff.2 ⟨hj.1, hjZ⟩, hj.2⟩))
      have hZc : ((inlFam Zd).filter (fun i => w ∈ regEdge i)).card ≤ 1 := by
        rw [inlFam, Finset.filter_map, Finset.card_map]
        exact hZddeg w
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    have hle' : (mdegree regEdge sst w : ℝ) ≤ mdegree regEdge s' w := by exact_mod_cast hle
    have hge' : (mdegree regEdge s' w : ℝ) ≤ mdegree regEdge sst w + 1 := by exact_mod_cast hge
    have h2 := abs_le.1 (hs'2 w)
    rw [abs_le]
    constructor <;> linarith
  have hCmmed : ∀ c ∈ Cm, c ∉ Cmed := fun c hc h =>
    Finset.disjoint_left.1 hCmB hc (Finset.mem_union.2 (Or.inl h))
  have hCbmed : ∀ c ∈ Cb, c ∉ Cmed := fun c hc h =>
    Finset.disjoint_left.1 hCbB hc (Finset.mem_union.2 (Or.inl h))
  have hclsnots : ∀ c, ∀ f ∈ cls c, (Sum.inl f : Finset V ⊕ (V × ℕ)) ∉ s' := by
    intro c f hf h
    have := (Finset.mem_filter.1 ((hs'1 f).1 h).1).2
    have := hclsbig c f hf
    omega
  have hclsnotR : ∀ c, ∀ f ∈ cls c, f ∉ twoEdges id H := by
    intro c f hf h
    have := hG2 f h
    have := hclsbig c f hf
    omega
  obtain ⟨Nst, hNst, hNstd, hNstdeg, hNstPC, hNstNPC⟩ := exists_mainMatchings h82 hH D hD23 hDn'
    S₂ hS₂U (fun h => by
      have h10 : (1 - 10 * t.ε) * Fintype.card V < U.card := by linarith
      have := hS h10
      linarith)
    R₂ 𝒱 hR₂G (nearFullVerts_mem_famV _ _ _ _) (univ_mem_famV _ _ _ _) habs₂ sst
    (hsst'.trans hs') hsstR hsstdeg Cm hCmc cls
    (fun c hc => ⟨hclsH c, hclsM c, fun f hf => ⟨fun h => hclsnots c f hf (hsst' h),
      fun h => hclsnotR c f hf (hR₂G h)⟩,
      (hcls_rest c (Finset.disjoint_left.1 hCmB hc)).trans A7⟩)
    (fun c _ d _ h => hclsd c d h)
    (fun j hj => (hmeet_large Cm hCmmed (regEdge j) (hsstR j hj).2).trans A7)
  have hNstPC' : NearlyPerfectCoverageOn regEdge Cm Nst U S₂ := by
    by_cases h : (U.card : ℝ) ≤ (1 - 2 * t.ε) * Fintype.card V
    · exact (hNstPC h).nearlyPerfectCoverageOn S₂
    · exact hNstNPC (not_le.1 h)
  obtain ⟨Mm, hMm⟩ : ∃ M : Fin (Fintype.card V) → Finset (Finset V),
      M = fun c => realPart (Nst c) := ⟨_, rfl⟩
  have hMmm : ∀ c ∈ Cm, IsMatchingFam id (Mm c) := fun c hc => by
    rw [hMm]; exact IsMatchingFam.realPart (hNst c hc).2.1
  have hMmH : ∀ c ∈ Cm, Mm c ⊆ H := by
    intro c hc f hf
    rw [hMm, mem_realPart] at hf
    exact Finset.inl_mem_disjSum.1 ((hNst c hc).1 hf)
  have hclsMm : ∀ c ∈ Cm, cls c ⊆ Mm c := by
    intro c hc f hf
    rw [hMm, mem_realPart]
    exact (hNst c hc).2.2.1 (inl_mem_inlFam.2 hf)
  -- an edge of `Mm c` is in the class, a non-reservoir small edge outside `Zd`, or in `R₂`
  have hMmext : ∀ c ∈ Cm, ∀ f ∈ Mm c, f ∈ cls c ∨
      (f ∈ smallEdges H K.r₁ ∧ f ∉ Rres ∧ f ∉ Zd) ∨ f ∈ R₂ := by
    intro c hc f hf
    rw [hMm, mem_realPart] at hf
    by_cases hfc : f ∈ cls c
    · exact Or.inl hfc
    · rcases (hNst c hc).2.2.2 _ (Finset.mem_sdiff.2 ⟨hf, fun h => hfc (inl_mem_inlFam.1 h)⟩)
        with h | h
      · obtain ⟨hs1, hs2⟩ := (hs'1 f).1 (hsst' h)
        have hfZ : f ∉ Zd := fun hZ => (Finset.mem_sdiff.1 (hsst ▸ h)).2 (inl_mem_inlFam.2 hZ)
        exact Or.inr (Or.inl ⟨hs1, hs2, hfZ⟩)
      · exact Or.inr (Or.inr h)
  obtain ⟨Zm, hZm⟩ : ∃ Z, Z = Cm.biUnion Mm := ⟨_, rfl⟩
  obtain ⟨R₃, hR₃⟩ : ∃ R, R = R₂ \ Zm := ⟨_, rfl⟩
  obtain ⟨S₃, hS₃⟩ : ∃ S', S' = S₂ \ Cm.biUnion (fun c => U \ covered regEdge (Nst c)) :=
    ⟨_, rfl⟩
  have hR₃R₂ : R₃ ⊆ R₂ := hR₃ ▸ Finset.sdiff_subset
  have hR₃G : R₃ ⊆ twoEdges id H := hR₃R₂.trans hR₂G
  have hR₃res : R₃ ⊆ Rres := hR₃R₂.trans hR₂res
  have hR₃Zm : ∀ e ∈ R₃, e ∉ Zm := fun e he => (Finset.mem_sdiff.1 (hR₃ ▸ he)).2
  have hS₃S₂ : S₃ ⊆ S₂ := hS₃ ▸ Finset.sdiff_subset
  have hS₃U : S₃ ⊆ U := hS₃S₂.trans hS₂U
  -- the reservoir edges used by the main matchings at a vertex
  have hR₂used : ∀ v, (degree (R₂ ∩ Zm) v : ℝ) ≤ 2 * t.γ * D := by
    intro v
    refine le_trans ?_ (hNstdeg v).1
    have : degree (R₂ ∩ Zm) v ≤
        ((Cm.biUnion Nst).filter fun j => regEdge j ∈ R₂ ∧ v ∈ regEdge j).card := by
      refine Finset.card_le_card_of_injOn (fun f => Sum.inl f) (fun f hf => ?_)
        (fun f _ g _ h => Sum.inl_injective h)
      obtain ⟨hf1, hvf⟩ := Finset.mem_filter.1 hf
      obtain ⟨hfR, hfZ⟩ := Finset.mem_inter.1 hf1
      rw [hZm] at hfZ
      obtain ⟨c, hc, hfc⟩ := Finset.mem_biUnion.1 hfZ
      rw [hMm, mem_realPart] at hfc
      exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨c, hc, hfc⟩, hfR, hvf⟩
    exact_mod_cast this
  have h2γ1 : 2 * t.γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have habs₃ : IsAbsorber id H 𝒱 R₃ t.ρa (4 * t.γ) K.ξ t.ε := by
    refine (IsAbsorber.of_subset_degree_le hρa1 h2γ1 hξ1 hε01 hH habs₂ hR₃R₂
      (α := 2 * t.γ) fun v => ?_).mono_gamma A9'
    have h1 : degree (R₂ \ R₃) v ≤ degree (R₂ ∩ Zm) v := by
      refine degree_mono (fun e he => ?_) v
      rw [Finset.mem_sdiff, hR₃, Finset.mem_sdiff] at he
      refine Finset.mem_inter.2 ⟨he.1, ?_⟩
      by_contra h
      exact he.2 ⟨he.1, h⟩
    have : (degree (R₂ \ R₃) v : ℝ) ≤ degree (R₂ ∩ Zm) v := by exact_mod_cast h1
    linarith [hR₂used v]
  have hS₃card : (S₂.card : ℝ) ≤ S₃.card + D := by
    have h1 : (Cm.biUnion fun c => U \ covered regEdge (Nst c)).card ≤ D := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ c ∈ Cm, (U \ covered regEdge (Nst c)).card ≤ ∑ _c ∈ Cm, 1 :=
            Finset.sum_le_sum fun c hc => (hNstPC'.2 c hc).1
        _ = D := by simp [hCmc]
    have h2 := Finset.card_le_card_sdiff_add_card (s := S₂)
      (t := Cm.biUnion fun c => U \ covered regEdge (Nst c))
    rw [← hS₃] at h2
    have : S₂.card ≤ S₃.card + D := by omega
    exact_mod_cast this
  /- ## Step 7 -/
  obtain ⟨Hrem, hHrem⟩ : ∃ X, X = smallEdges H K.r₁ \ (Rres ∪ Zd ∪ Zm) := ⟨_, rfl⟩
  have hHremH : Hrem ⊆ H := hHrem ▸ (Finset.sdiff_subset.trans smallEdges_subset)
  have hHrem_mem : ∀ e ∈ Hrem, e ∈ smallEdges H K.r₁ ∧ e ∉ Rres ∧ e ∉ Zd ∧ e ∉ Zm := by
    intro e he
    rw [hHrem, Finset.mem_sdiff, Finset.mem_union, Finset.mem_union] at he
    exact ⟨he.1, fun h => he.2 (Or.inl (Or.inl h)), fun h => he.2 (Or.inl (Or.inr h)),
      fun h => he.2 (Or.inr h)⟩
  have hHremdeg : ∀ v, (degree Hrem v : ℝ) ≤ 2 * t.γ * D := by
    intro v
    refine le_trans ?_ (hNstdeg v).2
    have : degree Hrem v ≤
        ((sst.filter fun j => v ∈ regEdge j) \ Cm.biUnion Nst).card := by
      refine Finset.card_le_card_of_injOn (fun f => Sum.inl f) (fun f hf => ?_)
        (fun f _ g _ h => Sum.inl_injective h)
      obtain ⟨hfH, hvf⟩ := Finset.mem_filter.1 hf
      obtain ⟨hs1, hs2, hs3, hs4⟩ := hHrem_mem f hfH
      refine Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨?_, hvf⟩, fun h => hs4 ?_⟩
      · rw [hsst]
        exact Finset.mem_sdiff.2 ⟨(hs'1 f).2 ⟨hs1, hs2⟩, fun h => hs3 (inl_mem_inlFam.1 h)⟩
      · obtain ⟨c, hc, hfc⟩ := Finset.mem_biUnion.1 h
        rw [hZm]
        exact Finset.mem_biUnion.2 ⟨c, hc, by rw [hMm, mem_realPart]; exact hfc⟩
    exact_mod_cast this
  have hCbc1 : 10 * Real.sqrt t.γ * D / 2 ≤ (Cb.card : ℝ) := by rw [hCbc]; exact A10
  have hCbc2 : (Cb.card : ℝ) ≤ 10 * Real.sqrt t.γ * D := by rw [hCbc]; exact hD'le
  obtain ⟨Mb, hMb, hMbd, hMbcov, hMbPC, hMbNPC⟩ := exists_buffMatchings h83 hH D hD23 hDn' Cb
    hCbc1 hCbc2 cls
    (fun c hc => ⟨hclsH c, hclsM c,
      (hcls_rest c (Finset.disjoint_left.1 hCbB hc)).trans A11⟩)
    (fun c _ d _ h => hclsd c d h) R₃ hR₃G
    (fun c _ => Finset.disjoint_left.2 fun f hfR hfc => hclsnotR c f hfc (hR₃G hfR))
    ((habs₃.mono_gamma A9'').mono_family (by
      intro X hX
      rw [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact univ_mem_famV _ _ _ _
      · exact nearFullVerts_mem_famV _ _ _ _))
    Hrem hHremH
    (Finset.disjoint_left.2 fun f hf hfR => (hHrem_mem f hf).2.1 (hR₃res hfR))
    (fun c _ => Finset.disjoint_left.2 fun f hf hfc => by
      have := (Finset.mem_filter.1 (hHrem_mem f hf).1).2
      have := hclsbig c f hfc
      omega)
    (fun v => (hHremdeg v).trans A12)
    (fun e he => (Finset.mem_filter.1 (hHrem_mem e he).1).2)
    (fun e he => (hmeet_large Cb hCbmed e (Finset.mem_filter.1 (hHrem_mem e he).1).2).trans A13)
    S₃ hS₃U (fun h => by
      have := hS h
      linarith)
  have hNPCb : NearlyPerfectCoverageOn id Cb Mb U S₃ := by
    by_cases h : (U.card : ℝ) ≤ (1 - 10 * t.ε) * Fintype.card V
    · exact (hMbPC h).nearlyPerfectCoverageOn S₃
    · exact hMbNPC (not_le.1 h)
  /- ## Step 8: all matchings together -/
  have hChmCd : ∀ c ∈ Chm, c ∉ Cd := fun c hc => (Finset.mem_sdiff.1 hc).2
  have hChmB : Chm ⊆ B := Finset.sdiff_subset
  have hCmnB : ∀ c ∈ Cm, c ∉ B := fun c hc => Finset.disjoint_left.1 hCmB hc
  have hCbnB : ∀ c ∈ Cb, c ∉ B := fun c hc => Finset.disjoint_left.1 hCbB hc
  have hCbnCm : ∀ c ∈ Cb, c ∉ Cm := fun c hc h => Finset.disjoint_left.1 hCmCb h hc
  obtain ⟨M, hM⟩ : ∃ M : Fin (Fintype.card V) → Finset (Finset V), M = fun c =>
      if c ∈ Cd then Md c else if c ∈ Chm then Mhm c else if c ∈ Cm then Mm c else Mb c :=
    ⟨_, rfl⟩
  have hMCd : ∀ c ∈ Cd, M c = Md c := fun c hc => by
    rw [hM]; simp only [hc, ↓reduceIte]
  have hMChm : ∀ c ∈ Chm, M c = Mhm c := fun c hc => by
    rw [hM]; simp only [hc, hChmCd c hc, ↓reduceIte]
  have hMCm : ∀ c ∈ Cm, M c = Mm c := fun c hc => by
    have h1 : c ∉ Cd := fun h => hCmnB c hc (hCdB h)
    have h2 : c ∉ Chm := fun h => hCmnB c hc (hChmB h)
    rw [hM]; simp only [hc, h1, h2, ↓reduceIte]
  have hMCb : ∀ c ∈ Cb, M c = Mb c := fun c hc => by
    have h1 : c ∉ Cd := fun h => hCbnB c hc (hCdB h)
    have h2 : c ∉ Chm := fun h => hCbnB c hc (hChmB h)
    rw [hM]; simp only [h1, h2, hCbnCm c hc, ↓reduceIte]
  have hIcases : ∀ c ∈ Cd ∪ (Chm ∪ Cm ∪ Cb), c ∈ Cd ∨ c ∈ Chm ∨ c ∈ Cm ∨ c ∈ Cb := by
    intro c hc
    rcases Finset.mem_union.1 hc with h | h
    · exact Or.inl h
    rcases Finset.mem_union.1 h with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hsubI : ∀ c ∈ Cd ∪ (Chm ∪ Cm ∪ Cb), M c ⊆ H := by
    intro c hc
    rcases hIcases c hc with h | h | h | h
    · rw [hMCd c h]; exact (hMd c h).1
    · rw [hMChm c h]; exact (hMhm c h).1
    · rw [hMCm c h]; exact hMmH c h
    · rw [hMCb c h]; exact (hMb c h).1
  have hmI : ∀ c ∈ Cd ∪ (Chm ∪ Cm ∪ Cb), IsMatchingFam id (M c) := by
    intro c hc
    rcases hIcases c hc with h | h | h | h
    · rw [hMCd c h]; exact hMdm c h
    · rw [hMChm c h]; exact hMhmm c h
    · rw [hMCm c h]; exact hMmm c h
    · rw [hMCb c h]; exact (hMb c h).2.1
  have hclsI : ∀ c ∈ Cd ∪ (Chm ∪ Cm ∪ Cb), cls c ⊆ M c := by
    intro c hc
    rcases hIcases c hc with h | h | h | h
    · rw [hMCd c h]; exact (hMd c h).2.2.1
    · rw [hMChm c h]; exact (hMhm c h).2.2.1
    · rw [hMCm c h]; exact hclsMm c h
    · rw [hMCb c h]; exact (hMb c h).2.2.1
  -- edges of `Zh` are class edges or edges of `R₁`
  have hZhmem : ∀ f ∈ Zh, (∃ c, f ∈ cls c) ∨ f ∈ R₁ := by
    intro f hf
    rw [hZh] at hf
    obtain ⟨c, hc, hfc⟩ := Finset.mem_biUnion.1 hf
    by_cases h : f ∈ cls c
    · exact Or.inl ⟨c, h⟩
    · exact Or.inr ((hMhm c hc).2.2.2 (Finset.mem_sdiff.2 ⟨hfc, h⟩))
  have hsmall_notZh : ∀ f, f.card ≤ K.r₁ → f ∉ Rres → f ∉ Zh := by
    intro f hf hfR hfZ
    rcases hZhmem f hfZ with ⟨c, hc⟩ | h
    · have := hclsbig c f hc; omega
    · exact hfR (hR₁res h)
  have hR₁card : ∀ f ∈ R₁, f.card = 2 := fun f hf => hG2 f (hR₁G hf)
  -- the edges outside the classes, and the earlier matchings they avoid
  have exCd : ∀ c ∈ Cd, ∀ f ∈ M c, f ∈ Zd ∧ (f ∉ cls c → f.card ≤ K.r₁) := by
    intro c hc f hf
    rw [hMCd c hc] at hf
    refine ⟨hZd ▸ Finset.mem_biUnion.2 ⟨c, hc, hf⟩, fun h => ?_⟩
    rw [hG2 f ((hMd c hc).2.2.2.1 f hf h)]
    omega
  have exChm : ∀ c ∈ Chm, ∀ f ∈ M c, f ∈ Zh ∧
      (f ∉ cls c → f.card ≤ K.r₁ ∧ f ∉ Zd) := by
    intro c hc f hf
    rw [hMChm c hc] at hf
    refine ⟨hZh ▸ Finset.mem_biUnion.2 ⟨c, hc, hf⟩, fun h => ?_⟩
    have hR := (hMhm c hc).2.2.2 (Finset.mem_sdiff.2 ⟨hf, h⟩)
    exact ⟨by rw [hR₁card f hR]; omega, hR₁Zd f hR⟩
  have exCm : ∀ c ∈ Cm, ∀ f ∈ M c, f ∈ Zm ∧
      (f ∉ cls c → f.card ≤ K.r₁ ∧ f ∉ Zd ∧ f ∉ Zh) := by
    intro c hc f hf
    rw [hMCm c hc] at hf
    refine ⟨hZm ▸ Finset.mem_biUnion.2 ⟨c, hc, hf⟩, fun h => ?_⟩
    rcases hMmext c hc f hf with h' | ⟨hs1, hs2, hs3⟩ | h'
    · exact absurd h' h
    · have hc1 := (Finset.mem_filter.1 hs1).2
      exact ⟨hc1, hs3, hsmall_notZh f hc1 hs2⟩
    · exact ⟨by rw [hR₁card f (hR₂R₁ h')]; omega, hR₁Zd f (hR₂R₁ h'), hR₂Zh f h'⟩
  have exCb : ∀ c ∈ Cb, ∀ f ∈ M c, f ∉ cls c →
      f.card ≤ K.r₁ ∧ f ∉ Zd ∧ f ∉ Zh ∧ f ∉ Zm := by
    intro c hc f hf h
    rw [hMCb c hc] at hf
    rcases Finset.mem_union.1 ((hMb c hc).2.2.2 (Finset.mem_sdiff.2 ⟨hf, h⟩)) with h' | h'
    · obtain ⟨hs1, hs2, hs3, hs4⟩ := hHrem_mem f h'
      have hc1 := (Finset.mem_filter.1 hs1).2
      exact ⟨hc1, hs3, hsmall_notZh f hc1 hs2, hs4⟩
    · exact ⟨by rw [hR₁card f (hR₂R₁ (hR₃R₂ h'))]; omega, hR₁Zd f (hR₂R₁ (hR₃R₂ h')),
        hR₂Zh f (hR₃R₂ h'), hR₃Zm f h'⟩
  have hsmallI : ∀ c ∈ Cd ∪ (Chm ∪ Cm ∪ Cb), ∀ f ∈ M c, f ∉ cls c → f.card ≤ K.r₁ := by
    intro c hc f hf h
    rcases hIcases c hc with h' | h' | h' | h'
    · exact (exCd c h' f hf).2 h
    · exact ((exChm c h' f hf).2 h).1
    · exact ((exCm c h' f hf).2 h).1
    · exact (exCb c h' f hf h).1
  have hdI : ∀ c ∈ Cd ∪ (Chm ∪ Cm ∪ Cb), ∀ d ∈ Cd ∪ (Chm ∪ Cm ∪ Cb), c ≠ d →
      Disjoint (M c) (M d) := by
    intro c hc d hd hcd
    rw [Finset.disjoint_left]
    intro f hfc hfd
    -- class edges
    have hcl : ∀ a ∈ Cd ∪ (Chm ∪ Cm ∪ Cb), ∀ b ∈ Cd ∪ (Chm ∪ Cm ∪ Cb), a ≠ b →
        f ∈ M a → f ∈ M b → f ∈ cls a → False := by
      intro a ha b hb hab hfa hfb hcla
      by_cases hclb : f ∈ cls b
      · exact hab ((mem_colorClass.1 hcla).2.symm.trans (mem_colorClass.1 hclb).2)
      · have := hsmallI b hb f hfb hclb
        have := hclsbig a f hcla
        omega
    by_cases hc' : f ∈ cls c
    · exact hcl c hc d hd hcd hfc hfd hc'
    by_cases hd' : f ∈ cls d
    · exact hcl d hd c hc (Ne.symm hcd) hfd hfc hd'
    rcases hIcases c hc with h1 | h1 | h1 | h1 <;> rcases hIcases d hd with h2 | h2 | h2 | h2
    · exact hcd (Finset.card_le_one.1 hCd1 c h1 d h2)
    · exact ((exChm d h2 f hfd).2 hd').2 (exCd c h1 f hfc).1
    · exact ((exCm d h2 f hfd).2 hd').2.1 (exCd c h1 f hfc).1
    · exact (exCb d h2 f hfd hd').2.1 (exCd c h1 f hfc).1
    · exact ((exChm c h1 f hfc).2 hc').2 (exCd d h2 f hfd).1
    · rw [hMChm c h1] at hfc; rw [hMChm d h2] at hfd
      exact Finset.disjoint_left.1 (hMhmd c h1 d h2 hcd) hfc hfd
    · exact ((exCm d h2 f hfd).2 hd').2.2 (exChm c h1 f hfc).1
    · exact (exCb d h2 f hfd hd').2.2.1 (exChm c h1 f hfc).1
    · exact ((exCm c h1 f hfc).2 hc').2.1 (exCd d h2 f hfd).1
    · exact ((exCm c h1 f hfc).2 hc').2.2 (exChm d h2 f hfd).1
    · rw [hMCm c h1, hMm, mem_realPart] at hfc; rw [hMCm d h2, hMm, mem_realPart] at hfd
      exact Finset.disjoint_left.1 (hNstd c h1 d h2 hcd) hfc hfd
    · exact (exCb d h2 f hfd hd').2.2.2 (exCm c h1 f hfc).1
    · exact (exCb c h1 f hfc hc').2.1 (exCd d h2 f hfd).1
    · exact (exCb c h1 f hfc hc').2.2.1 (exChm d h2 f hfd).1
    · exact (exCb c h1 f hfc hc').2.2.2 (exCm d h2 f hfd).1
    · rw [hMCb c h1] at hfc; rw [hMCb d h2] at hfd
      exact Finset.disjoint_left.1 (hMbd c h1 d h2 hcd) hfc hfd
  /- ## Step 9: degrees -/
  obtain ⟨cov, hcov⟩ : ∃ cov : Fin (Fintype.card V) → Finset V, cov = fun c =>
      if c ∈ Cm then covered regEdge (Nst c) else covered id (M c) := ⟨_, rfl⟩
  have hcovCm : ∀ c ∈ Cm, cov c = covered regEdge (Nst c) := fun c hc => by
    rw [hcov]; simp only [hc, ↓reduceIte]
  have hcovn : ∀ c ∉ Cm, cov c = covered id (M c) := fun c hc => by
    rw [hcov]; simp only [hc, ↓reduceIte]
  have hCdCm : ∀ c ∈ Cd, c ∉ Cm := fun c hc h => hCmnB c h (hCdB hc)
  have hChmCm : ∀ c ∈ Chm, c ∉ Cm := fun c hc h => hCmnB c h (hChmB hc)
  have hdisjCdL : Disjoint Cd (Chm ∪ Cm ∪ Cb) := by
    rw [Finset.disjoint_left]
    intro c hc h
    rcases Finset.mem_union.1 h with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact hChmCd c h hc
      · exact hCmnB c h (hCdB hc)
    · exact hCbnB c h (hCdB hc)
  have hsing : ∀ w, ((Cd ∪ (Chm ∪ Cm ∪ Cb)).filter fun c =>
      w ∈ cov c ∧ w ∉ covered id (M c)).card ≤ Fintype.card V - 3 - degree H w := by
    intro w
    set T := (Cd ∪ (Chm ∪ Cm ∪ Cb)).filter fun c => w ∈ cov c ∧ w ∉ covered id (M c)
    have hT : ∀ c ∈ T, ∃ k, (Sum.inr (w, k) : Finset V ⊕ (V × ℕ)) ∈ Nst c ∧ c ∈ Cm ∧
        k < Fintype.card V - 3 - degree H w := by
      intro c hc
      obtain ⟨hcI, hw1, hw2⟩ := Finset.mem_filter.1 hc
      have hcCm : c ∈ Cm := by
        by_contra h
        rw [hcovn c h] at hw1
        exact hw2 hw1
      rw [hcovCm c hcCm] at hw1
      rw [hMCm c hcCm, hMm] at hw2
      obtain ⟨j, hj, hwj⟩ := mem_covered.1 hw1
      rcases j with f | ⟨w', k⟩
      · exact absurd (mem_covered.2 ⟨f, mem_realPart.2 hj, hwj⟩) hw2
      · simp only [regEdge_inr, Finset.mem_singleton] at hwj
        subst hwj
        have hjr := (hNst c hcCm).1 hj
        simp only [regIndex, Finset.inr_mem_disjSum, Finset.mem_filter] at hjr
        exact ⟨k, hj, hcCm, hjr.2⟩
    choose! kf hkf using hT
    calc T.card ≤ (Finset.range (Fintype.card V - 3 - degree H w)).card := by
          refine Finset.card_le_card_of_injOn kf (fun c hc => Finset.mem_range.2 (hkf c hc).2.2)
            (fun c hc d hd hcd => ?_)
          by_contra hne
          have h1 := (hkf c hc).1
          have h2 := (hkf d hd).1
          rw [show kf c = kf d from hcd] at h1
          exact Finset.disjoint_left.1 (hNstd c (hkf c hc).2.1 d (hkf d hd).2.1 hne) h1 h2
      _ = Fintype.card V - 3 - degree H w := Finset.card_range _
  have hId : ∀ c ∈ Cd, degEq H (Fintype.card V - 1) ⊆ cov c := by
    intro c hc
    rw [hcovn c (hCdCm c hc), hMCd c hc]
    exact (hMd c hc).2.2.2.2.1
  have hId2 : ∀ c ∈ Cd, ∀ v, degree H v = Fintype.card V - 2 → v ∉ cov c → v ∉ S₁ := by
    intro c hc v hv hvc hvS
    rw [hcovn c (hCdCm c hc), hMCd c hc] at hvc
    rw [hS₁] at hvS
    exact (Finset.mem_sdiff.1 hvS).2
      (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_sdiff.2 ⟨mem_degEq.2 hv, hvc⟩⟩)
  -- the misses of the later colours
  have hmissChm : ∀ c ∈ Chm, cov c = covered id (Mhm c) := fun c hc => by
    rw [hcovn c (hChmCm c hc), hMChm c hc]
  have hmissCb : ∀ c ∈ Cb, cov c = covered id (Mb c) := fun c hc => by
    rw [hcovn c (hCbnCm c hc), hMCb c hc]
  have hL2 : ∀ c ∈ Chm ∪ Cm ∪ Cb, (U \ cov c).card ≤ 1 ∧ U \ cov c ⊆ S₁ := by
    intro c hc
    rcases Finset.mem_union.1 hc with h | h
    · rcases Finset.mem_union.1 h with h | h
      · rw [hmissChm c h]; exact hNPCh.2 c h
      · rw [hcovCm c h]
        exact ⟨(hNstPC'.2 c h).1, (hNstPC'.2 c h).2.trans hS₂S₁⟩
    · rw [hmissCb c h]
      exact ⟨(hNPCb.2 c h).1, (hNPCb.2 c h).2.trans (hS₃S₂.trans hS₂S₁)⟩
  have hL1 : ∀ u ∈ U, ((Chm ∪ Cm ∪ Cb).filter fun c => u ∉ cov c).card ≤ 1 := by
    intro u hu
    have hsplit : ((Chm ∪ Cm ∪ Cb).filter fun c => u ∉ cov c).card ≤
        (Chm.filter fun c => u ∉ covered id (Mhm c)).card +
          (Cm.filter fun c => u ∉ covered regEdge (Nst c)).card +
          (Cb.filter fun c => u ∉ covered id (Mb c)).card := by
      rw [Finset.filter_union, Finset.filter_union]
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add (le_of_eq ?_) (le_of_eq ?_)))
        (le_of_eq ?_))
      · congr 1; exact Finset.filter_congr fun c hc => by rw [hmissChm c hc]
      · congr 1; exact Finset.filter_congr fun c hc => by rw [hcovCm c hc]
      · congr 1; exact Finset.filter_congr fun c hc => by rw [hmissCb c hc]
    have ha := hNPCh.1 u hu
    have hb := hNstPC'.1 u hu
    have hc := hNPCb.1 u hu
    -- a vertex missed by an earlier family is not missed later
    have hab : (Chm.filter fun c => u ∉ covered id (Mhm c)).card = 0 ∨
        ((Cm.filter fun c => u ∉ covered regEdge (Nst c)).card = 0 ∧
          (Cb.filter fun c => u ∉ covered id (Mb c)).card = 0) := by
      by_cases h0 : (Chm.filter fun c => u ∉ covered id (Mhm c)).card = 0
      · exact Or.inl h0
      refine Or.inr ?_
      obtain ⟨c, hcf⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
      obtain ⟨hcC, huc⟩ := Finset.mem_filter.1 hcf
      have huS₂ : u ∉ S₂ := by
        rw [hS₂]
        intro h
        exact (Finset.mem_sdiff.1 h).2 (Finset.mem_biUnion.2 ⟨c, hcC, Finset.mem_sdiff.2 ⟨hu, huc⟩⟩)
      constructor
      · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun d hd hud => huS₂ ?_)
        exact (hNstPC'.2 d hd).2 (Finset.mem_sdiff.2 ⟨hu, hud⟩)
      · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun d hd hud => huS₂ ?_)
        exact hS₃S₂ ((hNPCb.2 d hd).2 (Finset.mem_sdiff.2 ⟨hu, hud⟩))
    have hbc : (Cm.filter fun c => u ∉ covered regEdge (Nst c)).card = 0 ∨
        (Cb.filter fun c => u ∉ covered id (Mb c)).card = 0 := by
      by_cases h0 : (Cm.filter fun c => u ∉ covered regEdge (Nst c)).card = 0
      · exact Or.inl h0
      refine Or.inr ?_
      obtain ⟨c, hcf⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
      obtain ⟨hcC, huc⟩ := Finset.mem_filter.1 hcf
      have huS₃ : u ∉ S₃ := by
        rw [hS₃]
        intro h
        exact (Finset.mem_sdiff.1 h).2 (Finset.mem_biUnion.2 ⟨c, hcC, Finset.mem_sdiff.2 ⟨hu, huc⟩⟩)
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun d hd hud => huS₃ ?_)
      exact (hNPCb.2 d hd).2 (Finset.mem_sdiff.2 ⟨hu, hud⟩)
    omega
  have hdegU : ∀ w, Fintype.card V - 2 ≤ degree H w → w ∈ U := fun w hw =>
    hH.mem_nearFullVerts_of_le_degree h2 hεn3 hw
  obtain ⟨Ha, Hb, Hc, Hd⟩ := degree_bounds_of_coverage hH h2 U S₁ Cd (Chm ∪ Cm ∪ Cb) hdisjCdL
    hCd1 M cov hsubI hmI hdI hsing hId hId2 hL1 hL2 hdegU
  /- ## Assembling the conclusions -/
  have hBI : ∀ c ∈ B, c ∈ Cd ∪ (Chm ∪ Cm ∪ Cb) := by
    intro c hc
    by_cases h : c ∈ Cd
    · exact Finset.mem_union.2 (Or.inl h)
    · exact Finset.mem_union.2 (Or.inr (Finset.mem_union.2 (Or.inl (Finset.mem_union.2
        (Or.inl (Finset.mem_sdiff.2 ⟨hc, h⟩))))))
  have hCmI : ∀ c ∈ Cm, c ∈ Cd ∪ (Chm ∪ Cm ∪ Cb) := fun c hc =>
    Finset.mem_union.2 (Or.inr (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr hc)))))
  have hT2 : ∀ c ∉ Cd ∪ (Chm ∪ Cm ∪ Cb), cls c ⊆ largeEdges HL K.r₀ \ hugeEdges HL K.β ∧
      ((covered id (cls c)).card : ℝ) ≤ K.β * Fintype.card V := by
    intro c hc
    have hcB : c ∉ B := fun h => hc (hBI c h)
    have hcmed : c ∉ Cmed := fun h => hcB (Finset.mem_union.2 (Or.inl h))
    refine ⟨fun e he => Finset.mem_sdiff.2 ⟨hcls_large c hcmed he, fun hhu => hcB ?_⟩,
      hcls_rest c hcB⟩
    exact Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨e, hhu, (mem_colorClass.1 he).2⟩))
  have hF3 : ∀ e ∈ H \ (Cd ∪ (Chm ∪ Cm ∪ Cb)).biUnion M,
      e ∈ Rres ∨ (e ∈ HL ∧ φ e ∉ Cd ∪ (Chm ∪ Cm ∪ Cb)) := by
    intro e he
    obtain ⟨heH, heM⟩ := Finset.mem_sdiff.1 he
    by_cases heHL : e ∈ HL
    · refine Or.inr ⟨heHL, fun hφI => heM (Finset.mem_biUnion.2 ⟨φ e, hφI, ?_⟩)⟩
      exact hclsI _ hφI (mem_colorClass.2 ⟨heHL, rfl⟩)
    by_cases heR : e ∈ Rres
    · exact Or.inl heR
    exfalso
    have hes : e ∈ smallEdges H K.r₁ :=
      Finset.mem_filter.2 ⟨heH, not_lt.1 fun h => heHL (Finset.mem_filter.2 ⟨heH, h⟩)⟩
    by_cases heZd : e ∈ Zd
    · rw [hZd] at heZd
      obtain ⟨c, hc, hec⟩ := Finset.mem_biUnion.1 heZd
      exact heM (Finset.mem_biUnion.2 ⟨c, Finset.mem_union.2 (Or.inl hc), (hMCd c hc) ▸ hec⟩)
    by_cases heZm : e ∈ Zm
    · rw [hZm] at heZm
      obtain ⟨c, hc, hec⟩ := Finset.mem_biUnion.1 heZm
      exact heM (Finset.mem_biUnion.2 ⟨c, hCmI c hc, (hMCm c hc) ▸ hec⟩)
    have heHrem : e ∈ Hrem := by
      rw [hHrem]
      refine Finset.mem_sdiff.2 ⟨hes, fun h => ?_⟩
      rcases Finset.mem_union.1 h with h | h
      · rcases Finset.mem_union.1 h with h | h
        · exact heR h
        · exact heZd h
      · exact heZm h
    obtain ⟨c, hc, hec⟩ := Finset.mem_biUnion.1 (hMbcov heHrem)
    refine heM (Finset.mem_biUnion.2 ⟨c, Finset.mem_union.2 (Or.inr (Finset.mem_union.2
      (Or.inr hc))), ?_⟩)
    rw [hMCb c hc]
    exact (Finset.mem_sdiff.1 hec).1
  have hIcard : ((Cd ∪ (Chm ∪ Cm ∪ Cb)).card : ℝ) ≤ B.card + D + D' := by
    have h1 : (Cd ∪ (Chm ∪ Cm ∪ Cb)).card ≤ Cd.card + (Chm.card + Cm.card + Cb.card) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
    have h2 : Chm.card + Cd.card = B.card := Finset.card_sdiff_add_card_eq_card hCdB
    have : (Cd ∪ (Chm ∪ Cm ∪ Cb)).card ≤ B.card + D + D' := by omega
    exact_mod_cast this
  have hF1 : ((Cd ∪ (Chm ∪ Cm ∪ Cb)).card : ℝ) ≤
      (1 - t.ρ + 12 * Real.sqrt t.γ) * Fintype.card V := by linarith
  have hUC1 : ∀ w ∉ U, degree (H \ (Cd ∪ (Chm ∪ Cm ∪ Cb)).biUnion M) w + 1 +
      (Cd ∪ (Chm ∪ Cm ∪ Cb)).card ≤ Fintype.card V := by
    intro w hw
    have hsub : H \ (Cd ∪ (Chm ∪ Cm ∪ Cb)).biUnion M ⊆ Rres ∪ largeEdges HL K.r₀ := by
      intro e he
      rcases hF3 e he with h | ⟨h1, h2⟩
      · exact Finset.mem_union.2 (Or.inl h)
      · exact Finset.mem_union.2 (Or.inr
          (Finset.mem_sdiff.1 ((hT2 _ h2).1 (mem_colorClass.2 ⟨h1, rfl⟩))).1)
    have h1 := (degree_mono hsub w).trans (degree_union_le _ _ w)
    have h1' : (degree (H \ (Cd ∪ (Chm ∪ Cm ∪ Cb)).biUnion M) w : ℝ) ≤
        degree Rres w + degree (largeEdges HL K.r₀) w := by exact_mod_cast h1
    have h2 := hRup w hw
    have h3 := hHLlin.degree_largeEdges_le (by exact_mod_cast hr₀ : 0 < K.r₀) w
    have : (degree (H \ (Cd ∪ (Chm ∪ Cm ∪ Cb)).biUnion M) w : ℝ) + 1 +
        (Cd ∪ (Chm ∪ Cm ∪ Cb)).card ≤ Fintype.card V := by linarith
    exact_mod_cast this
  refine ⟨Cd ∪ (Chm ∪ Cm ∪ Cb), M, hmI, fun c hc e he heHL => ?_, hF3, fun w => ?_,
    fun w hw => ?_, fun hcond w => ?_,
    ?_, hT2, fun himg c hc => ?_, hF1, fun w => ?_⟩
  · by_contra h
    have h1 := hsmallI c hc e he (fun h' => h (mem_colorClass.1 h').2)
    have h2 := (Finset.mem_filter.1 heHL).2
    omega
  · by_cases hwU : w ∈ U
    · by_cases hd : degree H w = Fintype.card V - 1
      · exact Hb w hd
      · have := Ha w hwU hd; omega
    · have := hUC1 w hwU; omega
  · by_cases hwU : w ∈ U
    · exact Ha w hwU hw
    · exact hUC1 w hwU
  · by_cases hwU : w ∈ U
    · by_cases hd : degree H w = Fintype.card V - 1
      · refine Hc w hd fun c hc => ?_
        rcases hcond with hdisj | hsmall
        · by_contra hwc
          have hwS : w ∈ S := hS₁S ((hL2 c hc).2 (Finset.mem_sdiff.2 ⟨hwU, hwc⟩))
          exact Finset.disjoint_left.1 hdisj hwS (mem_degEq.2 hd)
        · rcases Finset.mem_union.1 hc with h | h
          · rcases Finset.mem_union.1 h with h | h
            · rw [hmissChm c h]; exact hMhmPC hsmall c h hwU
            · rw [hcovCm c h]
              exact hNstPC (by linarith) c h hwU
          · rw [hmissCb c h]; exact hMbPC hsmall c h hwU
      · exact Ha w hwU hd
    · exact hUC1 w hwU
  · refine le_trans (Finset.card_le_card fun w hw => ?_) (Hd.trans (Finset.card_le_card
      Finset.subset_union_right))
    obtain ⟨-, hw⟩ := Finset.mem_filter.1 hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hwU : w ∈ U
    · refine ⟨hwU, ?_⟩
      by_cases hd : degree H w = Fintype.card V - 1
      · by_contra hall
        push Not at hall
        have := Hc w hd hall
        omega
      · have := Ha w hwU hd; omega
    · have := hUC1 w hwU; omega
  · -- T1
    refine Finset.eq_empty_of_forall_notMem fun e he => ?_
    have hLD : L.card ≤ D := by
      have h1 : L.card ≤ (HL.image φ).card :=
        Finset.card_le_card (Finset.sdiff_subset.trans
          (Finset.image_subset_image (Finset.filter_subset _ _)))
      have h1' : (L.card : ℝ) ≤ (HL.image φ).card := by exact_mod_cast h1
      have : (L.card : ℝ) < D + 1 := by linarith
      have : L.card < D + 1 := by exact_mod_cast this
      omega
    have hcB : c ∉ B := fun h => hc (hBI c h)
    have hel := (Finset.mem_sdiff.1 ((hT2 c hc).1 he)).1
    have hcL : c ∈ L := Finset.mem_sdiff.2 ⟨Finset.mem_image.2 ⟨e, hel,
      (mem_colorClass.1 he).2⟩, hcB⟩
    exact hc (hCmI c (hLCm hLD hcL))
  · -- (11.15)
    have hsub : Rres ∩ (Cd ∪ (Chm ∪ Cm ∪ Cb)).biUnion M ⊆
        (Cd ∪ (Chm ∪ Cb)).biUnion M ∪ (R₂ ∩ Zm) := by
      intro f hf
      obtain ⟨hfR, hfM⟩ := Finset.mem_inter.1 hf
      obtain ⟨c, hc, hfc⟩ := Finset.mem_biUnion.1 hfM
      rcases hIcases c hc with h | h | h | h
      · exact Finset.mem_union.2 (Or.inl (Finset.mem_biUnion.2
          ⟨c, Finset.mem_union.2 (Or.inl h), hfc⟩))
      · exact Finset.mem_union.2 (Or.inl (Finset.mem_biUnion.2
          ⟨c, Finset.mem_union.2 (Or.inr (Finset.mem_union.2 (Or.inl h))), hfc⟩))
      · rw [hMCm c h] at hfc
        rcases hMmext c h f hfc with h' | ⟨-, h', -⟩ | h'
        · exact absurd (hRres hfR) (hclsnotR c f h')
        · exact absurd hfR h'
        · exact Finset.mem_union.2 (Or.inr (Finset.mem_inter.2 ⟨h', hZm ▸
            Finset.mem_biUnion.2 ⟨c, h, hfc⟩⟩))
      · exact Finset.mem_union.2 (Or.inl (Finset.mem_biUnion.2
          ⟨c, Finset.mem_union.2 (Or.inr (Finset.mem_union.2 (Or.inr h))), hfc⟩))
    have hm' : ∀ c ∈ Cd ∪ (Chm ∪ Cb), IsMatchingFam id (M c) := by
      intro c hc
      refine hmI c ?_
      rcases Finset.mem_union.1 hc with h | h
      · exact Finset.mem_union.2 (Or.inl h)
      · rcases Finset.mem_union.1 h with h | h
        · exact Finset.mem_union.2 (Or.inr (Finset.mem_union.2 (Or.inl
            (Finset.mem_union.2 (Or.inl h)))))
        · exact Finset.mem_union.2 (Or.inr (Finset.mem_union.2 (Or.inr h)))
    have h1 := (degree_mono hsub w).trans (degree_union_le _ _ w)
    have h2 := degree_biUnion_le_card (Cd ∪ (Chm ∪ Cb)) M hm' w
    have h3 : (Cd ∪ (Chm ∪ Cb)).card ≤ Cd.card + (Chm.card + Cb.card) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    have h4 : (degree (Rres ∩ (Cd ∪ (Chm ∪ Cm ∪ Cb)).biUnion M) w : ℝ) ≤
        Cd.card + (Chm.card + Cb.card) + degree (R₂ ∩ Zm) w := by
      have : degree (Rres ∩ (Cd ∪ (Chm ∪ Cm ∪ Cb)).biUnion M) w ≤
          Cd.card + (Chm.card + Cb.card) + degree (R₂ ∩ Zm) w := by omega
      exact_mod_cast this
    have h5 : (Cd.card : ℝ) ≤ 1 := by exact_mod_cast hCd1
    have h6 : (Cb.card : ℝ) = D' := by exact_mod_cast hCbc
    linarith [hR₂used w]

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
