/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Elementary tools for list edge colourings of linear hypergraphs

Combinatorial and numerical facts used to prove the weak form of Kahn's list edge colouring
theorem (called Theorem 4.6′ here: the case $D \ge \sqrt n$ of Theorem 4.6 of D. Y. Kang,
T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*,
Ann. of Math. 198 (2023), 537–618, arXiv:2101.04698).

## Main results

* `exists_listEdgeColoring`: greedy list edge colouring; if every edge $e$ meets fewer other
  edges than its list $L(e)$ has colours, there is a proper edge colouring with
  $\varphi(e) \in L(e)$.
* `isLinear_powersetCard_two`, `degree_powersetCard_two`: the complete graph on a finite type,
  as the hypergraph of its two-element subsets, is linear and $(|V| - 1)$-regular.
* `card_le_one_add_card_mul`: a hypergraph with maximum degree at most $D$ has at most
  $1 + |V| D$ edges.
* `rpow_one_div_le_of_le_pow`, `pow_le_rpow_two_mul_log`, `rpow_one_div_twenty_mul_le`:
  estimates for real powers.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

open Finset

variable {V : Type*} [DecidableEq V]

/-- **Greedy list edge colouring.** Let $V$ be a type, let $H$ be a finite hypergraph on $V$ (a
finite set of finite subsets of $V$), let $\kappa$ be a nonempty set of colours, and give every
finite set $e \subseteq V$ a finite list $L(e) \subseteq \kappa$. Suppose that every edge
$e \in H$ meets fewer other edges than its list has colours:
$|\{f \in H : f \ne e,\ e \cap f \ne \emptyset\}| < |L(e)|$. Then there is a map $\varphi$
from the finite subsets of $V$ to $\kappa$ that colours the edges of $H$ properly (distinct
edges of $H$ that share a vertex get distinct colours) with $\varphi(e) \in L(e)$ for every
$e \in H$.

The greedy argument, colouring the edges one at a time, is derived here. -/
theorem exists_listEdgeColoring {κ : Type*} [Nonempty κ]
    (H : Finset (Finset V)) (L : Finset V → Finset κ)
    (hroom : ∀ e ∈ H, #(H.filter fun f => f ≠ e ∧ (e ∩ f).Nonempty) < #(L e)) :
    ∃ φ : Finset V → κ, IsProperEdgeColoring H φ ∧ ∀ e ∈ H, φ e ∈ L e := by
  classical
  induction H using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => Classical.arbitrary κ, fun e he => absurd he (notMem_empty e),
      fun e he => absurd he (notMem_empty e)⟩
  | insert a s ha ih =>
    obtain ⟨φ, hφ, hL⟩ := ih fun e he =>
      lt_of_le_of_lt (card_le_card (filter_subset_filter _ (subset_insert a s)))
        (hroom e (mem_insert_of_mem he))
    have hNsub : (s.filter fun f => (a ∩ f).Nonempty) ⊆
        (insert a s).filter fun f => f ≠ a ∧ (a ∩ f).Nonempty := by
      intro f hf
      rw [mem_filter] at hf ⊢
      exact ⟨mem_insert_of_mem hf.1, fun h => ha (h ▸ hf.1), hf.2⟩
    have hcard : #((s.filter fun f => (a ∩ f).Nonempty).image φ) < #(L a) :=
      lt_of_le_of_lt (card_image_le.trans (card_le_card hNsub)) (hroom a (mem_insert_self a s))
    obtain ⟨x, hxL, hxN⟩ := exists_mem_notMem_of_card_lt_card hcard
    have hval : ∀ f ∈ s, Function.update φ a x f = φ f := fun f hf =>
      Function.update_of_ne (fun h : f = a => ha (h ▸ hf)) _ _
    have hnb : ∀ f ∈ s, (a ∩ f).Nonempty → φ f ≠ x := fun f hf hint h =>
      hxN (mem_image.2 ⟨f, mem_filter.2 ⟨hf, hint⟩, h⟩)
    refine ⟨Function.update φ a x, ?_, ?_⟩
    · intro f hf g hg hfg hint
      rw [mem_insert] at hf hg
      rcases hf with hf | hf <;> rcases hg with hg | hg
      · exact absurd (hf.trans hg.symm) hfg
      · rw [hf, Function.update_self, hval g hg]
        exact (hnb g hg (hf ▸ hint)).symm
      · rw [hg, Function.update_self, hval f hf]
        exact hnb f hf (by rw [inter_comm]; exact hg ▸ hint)
      · rw [hval f hf, hval g hg]
        exact hφ f hf g hg hfg hint
    · intro e he
      rcases mem_insert.1 he with he | he
      · rw [he, Function.update_self]
        exact hxL
      · rw [hval e he]
        exact hL e he

-- **The complete graph is linear.** Let $\alpha$ be a finite type. The hypergraph whose edges
-- are all two-element subsets of $\alpha$ (the complete graph on $\alpha$) is linear: two distinct
-- two-element subsets of $\alpha$ share at most one element.
theorem isLinear_powersetCard_two (α : Type*) [Fintype α] [DecidableEq α] :
    IsLinear ((univ : Finset α).powersetCard 2) := by
  intro e he f hf hef
  rw [mem_powersetCard] at he hf
  by_contra h
  rw [not_le] at h
  have h1 : e ∩ f = e := eq_of_subset_of_card_le inter_subset_left (by omega)
  have h2 : e ∩ f = f := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact hef (h1.symm.trans h2)

-- **Degrees in the complete graph.** Let $\alpha$ be a finite type. Every $x \in \alpha$ lies
-- in exactly $|\alpha| - 1$ two-element subsets of $\alpha$; that is, every vertex of the complete
-- graph on $\alpha$ has degree $|\alpha| - 1$.
theorem degree_powersetCard_two {α : Type*} [Fintype α] [DecidableEq α] (x : α) :
    degree ((univ : Finset α).powersetCard 2) x = Fintype.card α - 1 := by
  have hfilt : ((univ : Finset α).powersetCard 2).filter (fun e => x ∈ e) =
      (univ.erase x).image (fun y => ({x, y} : Finset α)) := by
    ext e
    rw [mem_filter, mem_powersetCard, mem_image]
    constructor
    · rintro ⟨⟨-, he⟩, hx⟩
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 he
      rcases mem_insert.1 hx with hxa | hxb
      · subst hxa
        exact ⟨b, mem_erase.2 ⟨hab.symm, mem_univ b⟩, rfl⟩
      · rw [mem_singleton] at hxb
        subst hxb
        exact ⟨a, mem_erase.2 ⟨hab, mem_univ a⟩, pair_comm _ _⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨subset_univ _, card_pair (mem_erase.1 hy).1.symm⟩, mem_insert_self x {y}⟩
  rw [degree, hfilt, card_image_of_injOn, card_erase_of_mem (mem_univ x), card_univ]
  intro y hy z hz hyz
  have hyx : y ≠ x := (mem_erase.1 (mem_coe.1 hy)).1
  have hyz' : ({x, y} : Finset α) = {x, z} := hyz
  have hmem : y ∈ ({x, z} : Finset α) := by
    rw [← hyz']
    exact mem_insert_of_mem (mem_singleton_self y)
  rcases mem_insert.1 hmem with h | h
  · exact absurd h hyx
  · exact mem_singleton.1 h

-- **Number of edges of a hypergraph of bounded degree.** Let $V$ be a finite set, let
-- $D \in \mathbb N$, and let $H$ be a finite hypergraph on $V$ in which every vertex $v$ has
-- degree $d_H(v) \le D$, that is, lies in at most $D$ edges of $H$. Then $|H| \le 1 + |V| D$; the
-- $1$ accounts for a possible empty edge.
theorem card_le_one_add_card_mul [Fintype V] (H : Finset (Finset V)) (D : ℕ)
    (hdeg : ∀ v, degree H v ≤ D) : #H ≤ 1 + Fintype.card V * D := by
  have hsub : H ⊆ insert ∅ (univ.biUnion fun v => H.filter fun e => v ∈ e) := by
    intro e he
    rcases e.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_biUnion.2 ⟨v, mem_univ v, mem_filter.2 ⟨he, hv⟩⟩)
  calc #H ≤ #(insert ∅ (univ.biUnion fun v => H.filter fun e => v ∈ e)) := card_le_card hsub
    _ ≤ #(univ.biUnion fun v => H.filter fun e => v ∈ e) + 1 := card_insert_le _ _
    _ ≤ (∑ v : V, #(H.filter fun e => v ∈ e)) + 1 := Nat.add_le_add_right card_biUnion_le 1
    _ ≤ (∑ _v : V, D) + 1 := Nat.add_le_add_right (sum_le_sum fun v _ => hdeg v) 1
    _ = 1 + Fintype.card V * D := by rw [sum_const, card_univ, smul_eq_mul]; ring

-- Bounding a root by a power: if $0 \le x \le y^k$ with $y \ge 0$ and $k \ge 1$, then
-- $x^{1/k} \le y$.
theorem rpow_one_div_le_of_le_pow {x y : ℝ} {k : ℕ} (hk : k ≠ 0) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ y ^ k) : x ^ (1 / (k : ℝ)) ≤ y := by
  calc x ^ (1 / (k : ℝ)) ≤ (y ^ k) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow hx h (by positivity)
    _ = y := by rw [one_div]; exact Real.pow_rpow_inv_natCast hy hk

-- Small powers below $x^{2 \log x}$: for $x \ge 8$ and $k \le 4$, $x^k \le x^{2 \log x}$.
theorem pow_le_rpow_two_mul_log {x : ℝ} (hx : 8 ≤ x) {k : ℕ} (hk : k ≤ 4) :
    x ^ k ≤ x ^ (2 * Real.log x) := by
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  have hk' : (k : ℝ) ≤ 4 := by exact_mod_cast hk
  have hlog : 2 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h2 := Real.exp_one_lt_d9
    have h3 := Real.exp_pos 1
    have h4 := mul_lt_mul'' h2 h2 h3.le h3.le
    rw [h1]
    linarith
  linarith

-- A twentieth root absorbs a constant: if $K \ge 1$ and $x \ge K^{20}$, then
-- $K x^{1/20} \le x$.
theorem rpow_one_div_twenty_mul_le {x K : ℝ} (hK : 1 ≤ K) (hx : K ^ 20 ≤ x) :
    x ^ (1 / 20 : ℝ) * K ≤ x := by
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  set t := x ^ (1 / 20 : ℝ) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg hx0 _
  have htx : t ^ 20 = x := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
    norm_num
  have hKt : K ≤ t := by
    have h1 : (K ^ 20) ^ (1 / 20 : ℝ) = K := by
      have := Real.pow_rpow_inv_natCast (by linarith : (0 : ℝ) ≤ K) (by norm_num : (20 : ℕ) ≠ 0)
      rw [show (1 / 20 : ℝ) = ((20 : ℕ) : ℝ)⁻¹ by norm_num]
      exact this
    rw [← h1]
    exact Real.rpow_le_rpow (by positivity) hx (by norm_num)
  have ht1 : 1 ≤ t := hK.trans hKt
  calc t * K ≤ t * t ^ 19 :=
        mul_le_mul_of_nonneg_left (hKt.trans (le_self_pow₀ ht1 (by norm_num))) ht0
    _ = t ^ 20 := by ring
    _ = x := htx

end MathlibExt.Combinatorics.LinearHypergraph
