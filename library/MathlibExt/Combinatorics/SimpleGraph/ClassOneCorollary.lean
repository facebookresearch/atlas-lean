/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.ClassOne
public import MathlibExt.Combinatorics.LinearHypergraph.Family
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Option
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lower regular graphs and graphs of class one

Observation 9.4 and Corollary 9.6 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus,
*A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618
(arXiv:2101.04698). A graph is a finite set of two-element vertex sets.

Observation 9.4 says that lower regularity survives deleting a set of edges of small maximum
degree, and adding a few vertices. Corollary 9.6 says that a lower $(p, \varepsilon)$-regular
graph on $n$ vertices whose degrees lie within $\eta n$ of its maximum degree $\Delta$, and which
has at least $\Delta$ vertices of degree less than $\Delta$, is $\Delta$-edge-colourable. It is
derived here from Theorem 9.5 (S. Glock, D. Kühn and D. Osthus), which is taken as a hypothesis.
For even $n$ Theorem 9.5 applies directly: lower regularity forces $\Delta$ to be linear in $n$,
which gives the deficiency condition (9.4). For odd $n$ a new vertex is joined to $\delta(G)$
vertices of degree less than $\Delta$; it is then a vertex of minimum degree satisfying (9.4),
and the new graph has an even number of vertices. (The paper joins the new vertex to
$\lfloor \Delta - 2\eta n \rfloor$ such vertices; any number between that and $\delta(G)$ works.)

## Main results

* `eBetween_le_sum_degree`: $e_G(S, T) \le \sum_{s \in S} d_G(s)$.
* `IsLowerReg.of_degree_sdiff_le`: Observation 9.4.1.
* `IsLowerRegGraphOn.univ_of_subset`: Observation 9.4.2.
* `IsLowerRegGraphOn.option`: lower regularity after adding one vertex.
* `IsLowerRegGraphOn.mul_le_of_degree_le`: lower regular graphs have linear maximum degree.
* `ErdosFaberLovasz.obs_9_4`: Observation 9.4.
* `ErdosFaberLovasz.cor_9_6`: Corollary 9.6, from Theorem 9.5.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

open Filter Finset Topology

variable {V : Type*} [DecidableEq V]

/-! ### Counting edges between two sets -/

-- **Monotonicity of $e_G(S, T)$.** If $G \subseteq H$, $S' \subseteq S$ and $T' \subseteq T$,
-- then $e_G(S', T') \le e_H(S, T)$.
private theorem eBetween_mono {G H : Finset (Finset V)} {S S' T T' : Finset V} (hGH : G ⊆ H)
    (hS : S' ⊆ S) (hT : T' ⊆ T) : eBetween G S' T' ≤ eBetween H S T := by
  unfold eBetween
  refine card_le_card fun p hp => ?_
  rw [mem_filter, mem_product] at hp ⊢
  exact ⟨⟨hS hp.1.1, hT hp.1.2⟩, hGH hp.2⟩

-- **Splitting $e_A(S, T)$.** If every element of $A$ lies in $B$ or in $C$, then
-- $e_A(S, T) \le e_B(S, T) + e_C(S, T)$.
theorem eBetween_le_add {A B C : Finset (Finset V)} (h : ∀ e ∈ A, e ∈ B ∨ e ∈ C)
    (S T : Finset V) : eBetween A S T ≤ eBetween B S T + eBetween C S T := by
  unfold eBetween
  refine (card_le_card fun p hp => ?_).trans (card_union_le _ _)
  rw [mem_filter] at hp
  rw [mem_union, mem_filter, mem_filter]
  exact (h _ hp.2).imp (fun h => ⟨hp.1, h⟩) fun h => ⟨hp.1, h⟩

-- **Edges between two sets and degrees.** Let $G$ be a finite family of finite subsets of a set $V$
-- and let $S, T \subseteq V$ be finite. Then $e_G(S, T) \le \sum_{s \in S} d_G(s)$, where
-- $e_G(S, T)$ is the number of pairs $(s, t) \in S \times T$ with $\{s, t\} \in G$ and $d_G(s)$ is
-- the number of members of $G$ containing $s$.
theorem eBetween_le_sum_degree (G : Finset (Finset V)) (S T : Finset V) :
    eBetween G S T ≤ ∑ s ∈ S, degree G s := by
  unfold eBetween
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := S)
    fun p hp => (mem_product.1 (mem_filter.1 (mem_coe.1 hp)).1).1]
  refine sum_le_sum fun s _ => ?_
  unfold degree
  refine card_le_card_of_injOn (fun p => ({p.1, p.2} : Finset V)) (fun p hp => ?_) ?_
  · rw [mem_coe, mem_filter, mem_filter] at hp
    obtain ⟨⟨-, hpG⟩, rfl⟩ := hp
    rw [mem_coe, mem_filter]
    exact ⟨hpG, mem_insert_self _ _⟩
  · intro p hp q hq hpq
    have hpq : ({p.1, p.2} : Finset V) = {q.1, q.2} := hpq
    rw [mem_coe, mem_filter] at hp hq
    have h1 : p.1 = q.1 := hp.2.trans hq.2.symm
    have hp2 : p.2 ∈ ({q.1, q.2} : Finset V) := by
      rw [← hpq]
      exact mem_insert_of_mem (mem_singleton_self _)
    have hq2 : q.2 ∈ ({p.1, p.2} : Finset V) := by
      rw [hpq]
      exact mem_insert_of_mem (mem_singleton_self _)
    refine Prod.ext h1 ?_
    rw [mem_insert, mem_singleton] at hp2 hq2
    rcases hp2 with h | h
    · rcases hq2 with h' | h'
      · rw [h, h']
        exact h1.symm
      · exact h'.symm
    · exact h

-- **Edges between two sets and maximum degree.** Let $G$ be a finite family of finite subsets of a
-- set $V$, let $\Delta$ be a natural number with $d_G(v) \le \Delta$ for every $v \in V$, where
-- $d_G(v)$ is the number of members of $G$ containing $v$, and let $S, T \subseteq V$ be finite.
-- Then $e_G(S, T) \le |S| \Delta$, where $e_G(S, T)$ is the number of pairs $(s, t) \in S \times T$
-- with $\{s, t\} \in G$.
theorem eBetween_le_card_mul {G : Finset (Finset V)} {Δ : ℕ} (hΔ : ∀ v, degree G v ≤ Δ)
    (S T : Finset V) : eBetween G S T ≤ S.card * Δ := by
  simpa [smul_eq_mul] using
    (eBetween_le_sum_degree G S T).trans (sum_le_card_nsmul S _ Δ fun v _ => hΔ v)

/-! ### Lower regularity -/

-- **Monotonicity of lower regularity.** If the graph $G$ is lower $(\rho, \xi)$-regular on $X$,
-- $\rho' \le \rho$ and $\xi \le \xi'$, then $G$ is lower $(\rho', \xi')$-regular on $X$.
theorem IsLowerRegGraphOn.mono {X : Finset V} {G : Finset (Finset V)} {ρ ξ ρ' ξ' : ℝ}
    (h : IsLowerRegGraphOn X G ρ ξ) (hρ : ρ' ≤ ρ) (hξ : ξ ≤ ξ') :
    IsLowerRegGraphOn X G ρ' ξ' := by
  intro S hS T hT hST hSc hTc
  have hX : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
  have h1 := h S hS T hT hST ((mul_le_mul_of_nonneg_right hξ hX).trans hSc)
    ((mul_le_mul_of_nonneg_right hξ hX).trans hTc)
  have h2 : 0 ≤ (ρ - ξ - (ρ' - ξ')) * ((S.card : ℝ) * T.card) :=
    mul_nonneg (by linarith) (by positivity)
  nlinarith

/-- **Observation 9.4.1 (deleting a sparse set of edges).** Let $V$ be a finite set of $n$ vertices,
let $G, R, R'$ be finite families of finite subsets of $V$, and let $\rho, \xi, \alpha$ be real
numbers with $\xi, \alpha \ge 0$. Write $e_G(S, T)$ for the number of pairs $(s, t) \in S \times T$
with $\{s, t\} \in G$, and call $R$ lower $(\rho, \xi, G)$-regular if
$e_{G \cap R}(S, T) \ge \rho\, e_G(S, T) - \xi |S||T|$ for all disjoint $S, T \subseteq V$ with
$|S|, |T| \ge \xi n$. If $R$ is lower $(\rho, \xi, G)$-regular and every vertex lies in at most
$\alpha n$ members of $R \setminus R'$, then $R'$ is lower $(\rho, \xi + \alpha^{1/2}, G)$-regular.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Observation 9.4, part (9.4.1))][kang2023efl]. -/
theorem IsLowerReg.of_degree_sdiff_le [Fintype V] {G R R' : Finset (Finset V)} {ρ ξ α : ℝ}
    (hR : IsLowerReg R G ρ ξ) (hξ : 0 ≤ ξ) (hα : 0 ≤ α)
    (hdeg : ∀ v, (degree (R \ R') v : ℝ) ≤ α * Fintype.card V) :
    IsLowerReg R' G ρ (ξ + α ^ (1 / 2 : ℝ)) := by
  intro S T hST hS hT
  set r : ℝ := α ^ (1 / 2 : ℝ) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hα _
  have hrr : r * r = α := by
    rw [hr, ← Real.sqrt_eq_rpow]
    exact Real.mul_self_sqrt hα
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hrn : 0 ≤ r * Fintype.card V := mul_nonneg hr0 hn
  have hξn : 0 ≤ ξ * Fintype.card V := mul_nonneg hξ hn
  have h1 := hR S T hST (by nlinarith) (by nlinarith)
  have h2 : (eBetween (G ∩ R) S T : ℝ) ≤ eBetween (G ∩ R') S T + eBetween (R \ R') S T := by
    have := eBetween_le_add (A := G ∩ R) (B := G ∩ R') (C := R \ R') (fun e he => by
      rw [mem_inter] at he
      by_cases h : e ∈ R'
      · exact Or.inl (mem_inter.2 ⟨he.1, h⟩)
      · exact Or.inr (mem_sdiff.2 ⟨he.2, h⟩)) S T
    exact_mod_cast this
  have h3 : (eBetween (R \ R') S T : ℝ) ≤ S.card * (α * Fintype.card V) := by
    calc (eBetween (R \ R') S T : ℝ) ≤ ∑ s ∈ S, (degree (R \ R') s : ℝ) := by
          exact_mod_cast eBetween_le_sum_degree (R \ R') S T
      _ ≤ ∑ _s ∈ S, α * Fintype.card V := sum_le_sum fun s _ => hdeg s
      _ = S.card * (α * Fintype.card V) := by rw [sum_const, nsmul_eq_mul]
  have hrT : r * Fintype.card V ≤ T.card := by nlinarith
  have h4 : (S.card : ℝ) * (α * Fintype.card V) ≤ S.card * (r * T.card) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc α * Fintype.card V = r * (r * Fintype.card V) := by rw [← hrr]; ring
      _ ≤ r * T.card := mul_le_mul_of_nonneg_left hrT hr0
  nlinarith

/-- **Observation 9.4.2 (adding a few vertices).** Let $V$ be a finite set of $n$ vertices, let
$X \subseteq V$, let $G, H$ be finite families of finite subsets of $V$, and let $\alpha, \xi, \rho$
be real numbers with $0 \le \alpha < 1$ and $\xi, \rho \ge 0$. Write $e_G(S, T)$ for the number of
pairs $(s, t) \in S \times T$ with $\{s, t\} \in G$, and call $G$ lower $(\rho, \xi)$-regular on
$Y \subseteq V$ if $e_G(S, T) \ge (\rho - \xi)|S||T|$ for all disjoint $S, T \subseteq Y$ with
$|S|, |T| \ge \xi |Y|$. If $G$ is lower $(\rho, \xi)$-regular on $X$, $G \subseteq H$ and
$n \le (1 + \alpha\xi)|X|$, then $H$ is lower $(\rho(1 - \alpha)^2, \xi/(1 - \alpha))$-regular on
$V$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Observation 9.4, part (9.4.2))][kang2023efl]. -/
theorem IsLowerRegGraphOn.univ_of_subset [Fintype V] {X : Finset V} {G H : Finset (Finset V)}
    {ρ ξ α : ℝ} (hG : IsLowerRegGraphOn X G ρ ξ) (hGH : G ⊆ H) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hξ : 0 ≤ ξ) (hρ : 0 ≤ ρ) (hcard : (Fintype.card V : ℝ) ≤ (1 + α * ξ) * X.card) :
    IsLowerRegGraphOn univ H (ρ * (1 - α) ^ 2) (ξ / (1 - α)) := by
  intro S _ T _ hST hS hT
  rw [card_univ] at hS hT
  have h1α : 0 < 1 - α := by linarith
  set q := ξ / (1 - α) with hq
  have hqα : q * (1 - α) = ξ := div_mul_cancel₀ ξ h1α.ne'
  have hq0 : 0 ≤ q := div_nonneg hξ h1α.le
  have hXn : (X.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ X
  have hout : ∀ A : Finset V, (A.card : ℝ) ≤ (A ∩ X).card + (Fintype.card V - X.card) := by
    intro A
    have h1 := card_inter_add_card_sdiff A X
    have h2 : (A \ X).card ≤ Xᶜ.card :=
      card_le_card fun a ha => mem_compl.2 (mem_sdiff.1 ha).2
    have h3 := card_add_card_compl X
    have h1' : (A.card : ℝ) = (A ∩ X).card + (A \ X).card := by exact_mod_cast h1.symm
    have h2' : ((A \ X).card : ℝ) ≤ Xᶜ.card := by exact_mod_cast h2
    have h3' : (X.card : ℝ) + Xᶜ.card = Fintype.card V := by exact_mod_cast h3
    linarith
  have hgap : (Fintype.card V : ℝ) - X.card ≤ α * ξ * X.card := by linarith
  have hξS : ξ * X.card ≤ (1 - α) * S.card := by
    calc ξ * X.card ≤ ξ * Fintype.card V := mul_le_mul_of_nonneg_left hXn hξ
      _ = (1 - α) * (q * Fintype.card V) := by rw [← hqα]; ring
      _ ≤ (1 - α) * S.card := mul_le_mul_of_nonneg_left hS h1α.le
  have hξT : ξ * X.card ≤ (1 - α) * T.card := by
    calc ξ * X.card ≤ ξ * Fintype.card V := mul_le_mul_of_nonneg_left hXn hξ
      _ = (1 - α) * (q * Fintype.card V) := by rw [← hqα]; ring
      _ ≤ (1 - α) * T.card := mul_le_mul_of_nonneg_left hT h1α.le
  have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have hSs := hout S
  have hTs := hout T
  have hαS : α * (ξ * X.card) ≤ α * ((1 - α) * S.card) := mul_le_mul_of_nonneg_left hξS hα0
  have hαT : α * (ξ * X.card) ≤ α * ((1 - α) * T.card) := mul_le_mul_of_nonneg_left hξT hα0
  have hααS : 0 ≤ α * α * S.card := by positivity
  have hααT : 0 ≤ α * α * T.card := by positivity
  have h1αS : (1 + α) * (ξ * X.card) ≤ (1 + α) * ((1 - α) * S.card) :=
    mul_le_mul_of_nonneg_left hξS (by linarith)
  have h1αT : (1 + α) * (ξ * X.card) ≤ (1 + α) * ((1 - α) * T.card) :=
    mul_le_mul_of_nonneg_left hξT (by linarith)
  have hS1 : (1 - α) * S.card ≤ (S ∩ X).card := by linarith
  have hT1 : (1 - α) * T.card ≤ (T ∩ X).card := by linarith
  have hS2 : ξ * X.card ≤ (S ∩ X).card := by linarith
  have hT2 : ξ * X.card ≤ (T ∩ X).card := by linarith
  have hST' : Disjoint (S ∩ X) (T ∩ X) := hST.mono inter_subset_left inter_subset_left
  have h1 := hG (S ∩ X) inter_subset_right (T ∩ X) inter_subset_right hST' hS2 hT2
  have h2 : (eBetween G (S ∩ X) (T ∩ X) : ℝ) ≤ eBetween H S T := by
    exact_mod_cast eBetween_mono hGH inter_subset_left inter_subset_left
  have hst0 : 0 ≤ (S.card : ℝ) * T.card := by positivity
  have hξq : ξ ≤ q := by linarith [mul_nonneg hq0 hα0]
  have hsq : (1 - α) ^ 2 ≤ 1 := by
    linarith [mul_nonneg hα0 (by linarith : (0 : ℝ) ≤ 2 - α)]
  have he0 : (0 : ℝ) ≤ eBetween H S T := Nat.cast_nonneg _
  rcases le_or_gt ρ ξ with hρξ | hρξ
  · have hc : 0 ≤ q - ρ * (1 - α) ^ 2 := by linarith [mul_le_mul_of_nonneg_left hsq hρ]
    linarith [mul_nonneg hc hst0]
  · have hprod : ((1 - α) * S.card) * ((1 - α) * T.card) ≤ ((S ∩ X).card : ℝ) * (T ∩ X).card :=
      mul_le_mul hS1 hT1 (mul_nonneg h1α.le hT0) (Nat.cast_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left hprod (by linarith : (0 : ℝ) ≤ ρ - ξ)
    have h4 : 0 ≤ (q - ξ * (1 - α) ^ 2) * ((S.card : ℝ) * T.card) :=
      mul_nonneg (by linarith [mul_le_mul_of_nonneg_left hsq hξ]) hst0
    linarith

-- **Lower regularity after adding a vertex.** Let $V$ be a finite set of $n$ vertices, let
-- $V^+ = V \cup \{\ast\}$ with a new vertex $\ast$, let $G$ be a finite family of finite subsets of
-- $V$ and $G'$ a finite family of finite subsets of $V^+$, and let $\rho, \xi$ be real numbers with
-- $\xi \le \rho$ and $\xi n \ge 2$. Write $e_G(S, T)$ for the number of pairs
-- $(s, t) \in S \times T$ with $\{s, t\} \in G$, and call $G$ lower $(\rho, \xi)$-regular on $V$ if
-- $e_G(S, T) \ge (\rho - \xi)|S||T|$ for all disjoint $S, T \subseteq V$ with $|S|, |T| \ge \xi n$.
-- If $G$ is lower $(\rho, \xi)$-regular on $V$ and every member of $G$ is a member of $G'$, then
-- $G'$ is lower $(\rho/2, 2\xi)$-regular on $V^+$.
theorem IsLowerRegGraphOn.option [Fintype V] {G : Finset (Finset V)}
    {G' : Finset (Finset (Option V))} {ρ ξ : ℝ} (hG : IsLowerRegGraphOn univ G ρ ξ)
    (hsub : ∀ e ∈ G, e.map Function.Embedding.some ∈ G') (hξρ : ξ ≤ ρ)
    (hn : 2 ≤ ξ * Fintype.card V) : IsLowerRegGraphOn univ G' (ρ / 2) (2 * ξ) := by
  intro S _ T _ hST hS hT
  rw [card_univ, Fintype.card_option, Nat.cast_add, Nat.cast_one] at hS hT
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hξ0 : 0 < ξ := by
    rcases le_or_gt ξ 0 with h | h
    · nlinarith [mul_le_mul_of_nonneg_right h hn0]
    · exact h
  have key : ∀ A : Finset (Option V),
      (A.card : ℝ) ≤ (univ.filter fun v => some v ∈ A).card + 1 := by
    intro A
    have hA : A ⊆ insert none ((univ.filter fun v => some v ∈ A).map Function.Embedding.some) := by
      intro x hx
      cases x with
      | none => exact mem_insert_self _ _
      | some v => exact mem_insert_of_mem (mem_map.2 ⟨v, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩)
    have := (card_le_card hA).trans (card_insert_le _ _)
    rw [card_map] at this
    exact_mod_cast this
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : Finset V, S₀ = univ.filter fun v => some v ∈ S := ⟨_, rfl⟩
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : Finset V, T₀ = univ.filter fun v => some v ∈ T := ⟨_, rfl⟩
  have memS : ∀ v, v ∈ S₀ ↔ some v ∈ S := fun v => by
    rw [hS₀, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have memT : ∀ v, v ∈ T₀ ↔ some v ∈ T := fun v => by
    rw [hT₀, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have hSc : (S.card : ℝ) ≤ S₀.card + 1 := by rw [hS₀]; exact key S
  have hTc : (T.card : ℝ) ≤ T₀.card + 1 := by rw [hT₀]; exact key T
  have hST₀ : Disjoint S₀ T₀ := by
    rw [disjoint_left]
    intro v hv hv'
    exact disjoint_left.1 hST ((memS v).1 hv) ((memT v).1 hv')
  have hS₀n : ξ * Fintype.card V ≤ S₀.card := by nlinarith
  have hT₀n : ξ * Fintype.card V ≤ T₀.card := by nlinarith
  have h1 := hG S₀ (subset_univ _) T₀ (subset_univ _) hST₀ (by rwa [card_univ])
    (by rwa [card_univ])
  have h2 : eBetween G S₀ T₀ ≤ eBetween G' S T := by
    unfold eBetween
    refine card_le_card_of_injOn (fun p => (some p.1, some p.2)) (fun p hp => ?_) ?_
    · rw [mem_coe, mem_filter, mem_product] at hp
      rw [mem_coe, mem_filter, mem_product]
      refine ⟨⟨(memS _).1 hp.1.1, (memT _).1 hp.1.2⟩, ?_⟩
      have e : ({some p.1, some p.2} : Finset (Option V)) =
          ({p.1, p.2} : Finset V).map Function.Embedding.some := by
        rw [map_insert, map_singleton]
        rfl
      change ({some p.1, some p.2} : Finset (Option V)) ∈ G'
      rw [e]
      exact hsub _ hp.2
    · intro p _ q _ h
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      exact Prod.ext h.1 h.2
  have h2' : (eBetween G S₀ T₀ : ℝ) ≤ eBetween G' S T := by exact_mod_cast h2
  have hS4 : (4 : ℝ) ≤ S.card := by nlinarith
  have hT4 : (4 : ℝ) ≤ T.card := by nlinarith
  have hS3 : 3 / 4 * (S.card : ℝ) ≤ S₀.card := by linarith
  have hT3 : 3 / 4 * (T.card : ℝ) ≤ T₀.card := by linarith
  have hprod : (3 / 4 * (S.card : ℝ)) * (3 / 4 * T.card) ≤ (S₀.card : ℝ) * T₀.card :=
    mul_le_mul hS3 hT3 (by positivity) (Nat.cast_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left hprod (by linarith : (0 : ℝ) ≤ ρ - ξ)
  have h4 : 0 ≤ (ρ / 16 + 23 * ξ / 16) * ((S.card : ℝ) * T.card) :=
    mul_nonneg (by linarith) (by positivity)
  nlinarith

-- **Lower regular graphs have linear maximum degree.** Let $V$ be a finite set of $n$ vertices,
-- let $G$ be a finite family of finite subsets of $V$, let $\rho, \xi$ be real numbers, and let
-- $\Delta, m$ be natural numbers. Write $e_G(S, T)$ for the number of pairs $(s, t) \in S \times T$
-- with $\{s, t\} \in G$ and $d_G(v)$ for the number of members of $G$ containing $v$, and suppose
-- $e_G(S, T) \ge (\rho - \xi)|S||T|$ for all disjoint $S, T \subseteq V$ with $|S|, |T| \ge \xi n$
-- ($G$ is lower $(\rho, \xi)$-regular on $V$). If $d_G(v) \le \Delta$ for every $v$, $0 < m$,
-- $2m \le n$ and $\xi n \le m$, then $(\rho - \xi) m \le \Delta$.
theorem IsLowerRegGraphOn.mul_le_of_degree_le [Fintype V] {G : Finset (Finset V)} {ρ ξ : ℝ}
    {Δ m : ℕ} (hG : IsLowerRegGraphOn univ G ρ ξ) (hΔ : ∀ v, degree G v ≤ Δ) (hm : 0 < m)
    (h2m : 2 * m ≤ Fintype.card V) (hξm : ξ * Fintype.card V ≤ m) : (ρ - ξ) * m ≤ Δ := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := m)
    (by rw [card_univ]; omega)
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (s := univ \ S) (n := m)
    (by rw [card_sdiff_of_subset (subset_univ _), card_univ, hS]; omega)
  have hST : Disjoint S T := disjoint_left.2 fun v hvS hvT => (mem_sdiff.1 (hT hvT)).2 hvS
  have h1 := hG S (subset_univ _) T (subset_univ _) hST (by rw [card_univ, hS]; exact hξm)
    (by rw [card_univ, hTc]; exact hξm)
  have h2 : (eBetween G S T : ℝ) ≤ S.card * Δ := by exact_mod_cast eBetween_le_card_mul hΔ S T
  rw [hS, hTc] at h1
  rw [hS] at h2
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  exact le_of_mul_le_mul_left (by nlinarith) hm'

/-! ### Adding a vertex -/

/-- The graph on `Option V` whose edges are the edges of `G` and the pairs $\{\ast, u\}$ for
$u \in T$, where $\ast$ is the new vertex `none`. -/
private def addVertex (G : Finset (Finset V)) (T : Finset V) : Finset (Finset (Option V)) :=
  G.image (Finset.map Function.Embedding.some) ∪
    T.image fun u => ({none, some u} : Finset (Option V))

private lemma card_eq_two_of_mem_addVertex {G : Finset (Finset V)} (hG : ∀ e ∈ G, e.card = 2)
    (T : Finset V) : ∀ e ∈ addVertex G T, e.card = 2 := by
  intro e he
  rw [addVertex, mem_union, mem_image, mem_image] at he
  rcases he with ⟨f, hf, rfl⟩ | ⟨u, -, rfl⟩
  · rw [card_map]
    exact hG f hf
  · exact card_pair (Option.some_ne_none u).symm

private lemma degree_le_degree_addVertex (G : Finset (Finset V)) (T : Finset V) (v : V) :
    degree G v ≤ degree (addVertex G T) (some v) := by
  unfold degree
  refine (card_image_of_injective (G.filter fun e => v ∈ e)
    (map_injective Function.Embedding.some)).ge.trans (card_le_card fun e he => ?_)
  obtain ⟨f, hf, rfl⟩ := mem_image.1 he
  rw [mem_filter] at hf ⊢
  exact ⟨mem_union_left _ (mem_image_of_mem _ hf.1), mem_map.2 ⟨v, hf.2, rfl⟩⟩

private lemma degree_addVertex_some_le (G : Finset (Finset V)) (T : Finset V) (v : V) :
    degree (addVertex G T) (some v) ≤ degree G v + (T.filter (· = v)).card := by
  unfold degree
  have hsub : (addVertex G T).filter (fun e => some v ∈ e) ⊆
      (G.filter fun e => v ∈ e).image (Finset.map Function.Embedding.some) ∪
        (T.filter (· = v)).image fun u => ({none, some u} : Finset (Option V)) := by
    intro e he
    rw [mem_filter, addVertex, mem_union, mem_image, mem_image] at he
    obtain ⟨⟨f, hf, rfl⟩ | ⟨u, hu, rfl⟩, hv⟩ := he
    · obtain ⟨a, ha, hav⟩ := mem_map.1 hv
      obtain rfl : a = v := Option.some_injective _ hav
      exact mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨hf, ha⟩))
    · rcases mem_insert.1 hv with h | h
      · exact absurd h (Option.some_ne_none v)
      · obtain rfl : v = u := Option.some_injective _ (mem_singleton.1 h)
        exact mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨hu, rfl⟩))
  exact (card_le_card hsub).trans
    ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))

private lemma degree_addVertex_none (G : Finset (Finset V)) (T : Finset V) :
    degree (addVertex G T) none = T.card := by
  unfold degree
  have h : (addVertex G T).filter (fun e => none ∈ e) =
      T.image fun u => ({none, some u} : Finset (Option V)) := by
    ext e
    rw [mem_filter, addVertex, mem_union]
    constructor
    · rintro ⟨hG | hT, hn⟩
      · obtain ⟨f, -, rfl⟩ := mem_image.1 hG
        obtain ⟨a, -, ha⟩ := mem_map.1 hn
        exact absurd ha (Option.some_ne_none a)
      · exact hT
    · intro he
      refine ⟨Or.inr he, ?_⟩
      obtain ⟨u, -, rfl⟩ := mem_image.1 he
      exact mem_insert_self _ _
  rw [h, card_image_of_injective]
  intro u u' huu
  have huu : ({none, some u} : Finset (Option V)) = {none, some u'} := huu
  have hu : some u ∈ ({none, some u'} : Finset (Option V)) := by
    rw [← huu]
    exact mem_insert_of_mem (mem_singleton_self _)
  rcases mem_insert.1 hu with h | h
  · exact absurd h (Option.some_ne_none u)
  · exact Option.some_injective _ (mem_singleton.1 h)

private lemma edgeColorable_of_addVertex {G : Finset (Finset V)} {T : Finset V} {k : ℕ}
    (h : EdgeColorable (addVertex G T) k) : EdgeColorable G k := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun e => c (e.map Function.Embedding.some), fun e he f hf hne hint => ?_⟩
  obtain ⟨x, hx⟩ := hint
  rw [mem_inter] at hx
  exact hc _ (mem_union_left _ (mem_image_of_mem _ he)) _
    (mem_union_left _ (mem_image_of_mem _ hf)) (fun h => hne (map_injective _ h))
    ⟨_, mem_inter.2 ⟨mem_map_of_mem _ hx.1, mem_map_of_mem _ hx.2⟩⟩

private lemma card_filter_le_sum_sub (G : Finset (Finset V)) (Δ : ℕ) (s : Finset V) :
    (s.filter fun v => degree G v < Δ).card ≤ ∑ v ∈ s, (Δ - degree G v) := by
  rw [card_eq_sum_ones, sum_filter]
  exact sum_le_sum fun v _ => by split_ifs <;> omega

namespace ErdosFaberLovasz

/-- **Observation 9.4 (robustness of lower regularity).** Let $\alpha, \xi, \rho \in (0, 1)$ and
let $V$ be a finite set of $n$ vertices. For finite families $G, R$ of finite subsets of $V$,
write $d_R(v)$ for the number of members of $R$ containing $v$ and $e_G(S, T)$ for the number of
pairs $(s, t) \in S \times T$ with $\{s, t\} \in G$. Call $R$ lower $(\rho, \xi, G)$-regular if
$e_{G \cap R}(S, T) \ge \rho\, e_G(S, T) - \xi |S||T|$ for all disjoint $S, T \subseteq V$ with
$|S|, |T| \ge \xi n$, and call $G$ lower $(\rho, \xi)$-regular on $X \subseteq V$ if
$e_G(S, T) \ge (\rho - \xi)|S||T|$ for all disjoint $S, T \subseteq X$ with
$|S|, |T| \ge \xi |X|$. Then:
(9.4.1) if $R' \subseteq R \subseteq G$, $R$ is lower $(\rho, \xi, G)$-regular and
$d_{R \setminus R'}(v) \le \alpha n$ for every vertex $v$, then $R'$ is lower
$(\rho, \xi + \alpha^{1/2}, G)$-regular;
(9.4.2) if $X \subseteq V$, every member of $G$ is a subset of $X$, $G \subseteq H$, every member
of $H$ has two elements, $G$ is lower $(\rho, \xi)$-regular on $X$ and $n \le (1 + \alpha\xi)|X|$,
then $H$ is lower $(\rho(1 - \alpha)^2, \xi/(1 - \alpha))$-regular on $V$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Observation 9.4)][kang2023efl]. -/
theorem obs_9_4 : Obs94Statement := by
  intro α hα ξ hξ ρ hρ V _ _
  exact ⟨fun G R R' _ hR _ hdeg => hR.of_degree_sdiff_le hξ.1.le hα.1.le hdeg,
    fun X G H _ hGH _ hG hcard => hG.univ_of_subset hGH hα.1.le hα.2 hξ.1.le hρ.1.le hcard⟩

/-- **Corollary 9.6, from Theorem 9.5.** A graph $G$ on a finite set $V$ of $n$ vertices is a
set of two-element subsets of $V$; $d_G(v)$ is the number of edges containing $v$, and $e_G(S, T)$
the number of pairs $(s, t) \in S \times T$ with $\{s, t\} \in G$. The graph $G$ is lower
$(p, \varepsilon)$-regular if $e_G(S, T) \ge (p - \varepsilon)|S||T|$ for all disjoint
$S, T \subseteq V$ with $|S|, |T| \ge \varepsilon n$, and $\Delta$-edge-colourable if some map from
edges to $\{0, \dots, \Delta - 1\}$ gives distinct colours to distinct edges that share a vertex.

Assume Theorem 9.5 (S. Glock, D. Kühn and D. Osthus) in the following form: for every
$p \in (0, 1)$ there are $\nu_0, \varepsilon_0 > 0$ such that for all $\nu \in (0, \nu_0)$ and
$\varepsilon \in (0, \varepsilon_0)$ there is $n_0$ such that for every $n \ge n_0$ with $n$ even,
every lower $(p, \varepsilon)$-regular graph $G$ on $n$ vertices is $\Delta$-edge-colourable
whenever $\Delta$ is a natural number with $d_G(v) \le \Delta$ for every $v$, with equality for
some $v$, $\Delta - d_G(v) \le \nu n$ for every $v$, and some vertex $w$ of minimum degree
satisfies $\Delta - d_G(w) \le \sum_{v \ne w} (\Delta - d_G(v))$.

Then for every $p \in (0, 1)$ there are $\eta_0, \varepsilon_0 > 0$ such that for all
$\eta \in (0, \eta_0)$ and $\varepsilon \in (0, \varepsilon_0)$ there is $n_0$ such that for every
$n \ge n_0$, every lower $(p, \varepsilon)$-regular graph $G$ on $n$ vertices is
$\Delta$-edge-colourable whenever $\Delta$ is a natural number with $d_G(v) \le \Delta$ for every
$v$, with equality for some $v$, $\Delta - d_G(v) \le \eta n$ for every $v$, and at least
$\Delta$ vertices have degree less than $\Delta$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Theorem 9.5 and Corollary 9.6)][kang2023efl]. -/
theorem cor_9_6 (h95 : Thm95Statement) : Cor96Statement := by
  intro p hp
  have hp2 : p / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hdouble : Tendsto (fun x : ℝ => 2 * x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun x hx => ?_⟩
    · have h0 : Tendsto (fun x : ℝ => 2 * x) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul (2 : ℝ)
      exact h0.mono_left nhdsWithin_le_nhds
    · exact Set.mem_Ioi.2 (mul_pos two_pos (Set.mem_Ioi.1 hx))
  have hmap : Tendsto (fun ηε : ℝ × ℝ => (ηε.1, 2 * ηε.2)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) :=
    tendsto_fst.prodMk (hdouble.comp tendsto_snd)
  have small : ∀ c : ℝ, 0 < c → ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x < c := fun c hc =>
    (eventually_mem_nhdsWithin.mono fun x hx => Set.mem_Ioi.1 hx).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hc))
  filter_upwards [hmap.eventually (h95 (p / 2) hp2),
    (small (p / 8) (by linarith [hp.1])).prod_inl _,
    (small (p / 4) (by linarith [hp.1])).prod_inr _] with ηε hP hη hε
  obtain ⟨η, ε⟩ := ηε
  obtain ⟨hη0, hηp⟩ := hη
  obtain ⟨hε0, hεp⟩ := hε
  dsimp only at hP hη0 hηp hε0 hεp ⊢
  have hP1 := (tendsto_add_atTop_nat 1).eventually hP
  have hbig : ∀ᶠ n : ℕ in atTop, max (8 / p) (2 / ε) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hP, hP1, hbig, eventually_ge_atTop 2] with n hQ hQ1 hn hn2
  rintro V _ _ hV G hG hreg Δ hΔ ⟨v₀, hv₀⟩ hclose hD
  have hpn : 8 ≤ p * n := by
    have := (div_le_iff₀ hp.1).1 ((le_max_left _ _).trans hn)
    linarith
  have hεn : 2 ≤ ε * n := by
    have := (div_le_iff₀ hε0).1 ((le_max_right _ _).trans hn)
    linarith
  obtain ⟨w, -, hw⟩ := exists_min_image univ (degree G) ⟨v₀, mem_univ _⟩
  rcases Nat.even_or_odd n with he | ho
  · -- `n` even: Theorem 9.5 applies to `G` itself.
    obtain ⟨m, hm⟩ := id he
    have hm0 : 0 < m := by omega
    have hnm : (n : ℝ) = m + m := by exact_mod_cast hm
    have hlarge := hreg.mul_le_of_degree_le hΔ hm0 (by omega) (by
      rw [hV, hnm]
      nlinarith [mul_nonneg (by linarith [hp.2] : (0 : ℝ) ≤ 1 / 2 - ε) (Nat.cast_nonneg m)])
    have hηn : η * n ≤ p / 8 * n := mul_le_mul_of_nonneg_right hηp.le (Nat.cast_nonneg _)
    have hεm : ε * m ≤ p / 4 * m := mul_le_mul_of_nonneg_right hεp.le (Nat.cast_nonneg _)
    have hΔbig : η * n + 1 ≤ (Δ : ℝ) := by
      rw [hnm] at hpn hηn ⊢
      nlinarith
    have hdw : 1 ≤ degree G w := by
      have h := hclose w
      have : (1 : ℝ) ≤ degree G w := by linarith
      exact_mod_cast this
    have hdef : Δ - degree G w ≤ Δ - 1 := by omega
    have hsum : Δ - 1 ≤ ∑ v ∈ univ.erase w, (Δ - degree G v) := by
      have h1 := card_filter_le_sum_sub G Δ (univ.erase w)
      rw [filter_erase] at h1
      have h2 := pred_card_le_card_erase (s := univ.filter fun v => degree G v < Δ) (a := w)
      omega
    exact hQ V hV G hG (hreg.mono (by linarith) (by linarith)) Δ hΔ ⟨v₀, hv₀⟩ hclose he
      ⟨w, fun v => hw v (mem_univ v), hdef.trans hsum⟩
  · -- `n` odd: add a vertex joined to `δ(G)` vertices of degree less than `Δ`.
    obtain ⟨T, hTD, hTc⟩ := exists_subset_card_eq ((hΔ w).trans hD)
    have hsome : ∀ v, degree (addVertex G T) (some v) ≤ degree G v + if v ∈ T then 1 else 0 :=
      fun v => by
        have h := degree_addVertex_some_le G T v
        rw [filter_eq'] at h
        split_ifs at h ⊢ <;> simpa using h
    have hΔ' : ∀ x, degree (addVertex G T) x ≤ Δ := by
      intro x
      cases x with
      | none =>
        rw [degree_addVertex_none, hTc]
        exact hΔ w
      | some v =>
        have h := hsome v
        split_ifs at h with hv
        · have := (mem_filter.1 (hTD hv)).2
          omega
        · have := hΔ v
          omega
    have hatt : degree (addVertex G T) (some v₀) = Δ := by
      have := degree_le_degree_addVertex G T v₀
      have := hΔ' (some v₀)
      omega
    have hclose' : ∀ x, (Δ : ℝ) - degree (addVertex G T) x ≤ η * ↑(n + 1) := by
      have hηn : η * n ≤ η * ↑(n + 1) :=
        mul_le_mul_of_nonneg_left (by push_cast; linarith) hη0.le
      intro x
      cases x with
      | none =>
        rw [degree_addVertex_none, hTc]
        linarith [hclose w]
      | some v =>
        have h2 : (degree G v : ℝ) ≤ degree (addVertex G T) (some v) := by
          exact_mod_cast degree_le_degree_addVertex G T v
        linarith [hclose v]
    have hmin : ∀ x, degree (addVertex G T) none ≤ degree (addVertex G T) x := by
      intro x
      cases x with
      | none => exact le_rfl
      | some v =>
        rw [degree_addVertex_none, hTc]
        exact (hw v (mem_univ v)).trans (degree_le_degree_addVertex G T v)
    have hsum' : Δ - degree (addVertex G T) none ≤
        ∑ x ∈ univ.erase none, (Δ - degree (addVertex G T) x) := by
      rw [degree_addVertex_none, hTc]
      have hsub : ((univ.filter fun v => degree G v < Δ) \ T).map Function.Embedding.some ⊆
          univ.erase none := by
        intro x hx
        obtain ⟨v, -, rfl⟩ := mem_map.1 hx
        exact mem_erase.2 ⟨Option.some_ne_none v, mem_univ _⟩
      have h1 : ((univ.filter fun v => degree G v < Δ) \ T).card ≤
          ∑ x ∈ ((univ.filter fun v => degree G v < Δ) \ T).map Function.Embedding.some,
            (Δ - degree (addVertex G T) x) := by
        rw [sum_map, card_eq_sum_ones]
        refine sum_le_sum fun v hv => ?_
        obtain ⟨hv1, hv2⟩ := mem_sdiff.1 hv
        have hvD := (mem_filter.1 hv1).2
        have h := hsome v
        simp only [hv2, ↓reduceIte, add_zero] at h
        change 1 ≤ Δ - degree (addVertex G T) (some v)
        omega
      have h2 : ∑ x ∈ ((univ.filter fun v => degree G v < Δ) \ T).map Function.Embedding.some,
            (Δ - degree (addVertex G T) x) ≤
          ∑ x ∈ univ.erase none, (Δ - degree (addVertex G T) x) :=
        sum_le_sum_of_subset hsub
      have h3 := card_le_card_sdiff_add_card (s := univ.filter fun v => degree G v < Δ) (t := T)
      have h4 := hΔ w
      omega
    have hreg' : IsLowerRegGraphOn univ (addVertex G T) (p / 2) (2 * ε) :=
      hreg.option (fun e he => mem_union_left _ (mem_image_of_mem _ he)) (by linarith [hp.1])
        (by rw [hV]; exact hεn)
    exact edgeColorable_of_addVertex (hQ1 (Option V) (by rw [Fintype.card_option, hV])
      (addVertex G T) (card_eq_two_of_mem_addVertex hG T) hreg' Δ hΔ' ⟨some v₀, hatt⟩ hclose'
      ho.add_one ⟨none, hmin, hsum'⟩)

end ErdosFaberLovasz

end MathlibExt.Combinatorics.LinearHypergraph
