/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Assembly.Steps
import MathlibExt.Combinatorics.LinearHypergraph.Assembly.Basic
import MathlibExt.Combinatorics.LinearHypergraph.Assembly.Claim
import MathlibExt.Combinatorics.LinearHypergraph.Assembly.Count
import MathlibExt.Combinatorics.LinearHypergraph.Absorption

/-!
# Steps 3–9 of the proof of the Erdős–Faber–Lovász theorem

The part of the proof of Theorem 1.1 in Section 11 of D. Y. Kang, T. Kelly, D. Kühn,
A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198
(2023), 537–618 (arXiv:2101.04698), common to the three cases of Step 1: given the colouring
$\varphi$ of the medium and large edges from Theorem 6.1, a reservoir $R_{\mathrm{res}}$
containing an absorber $R_{\mathrm{abs}}$ (Step 2), the regularised sub-multi-hypergraph $H'$
from Lemma 10.6 and the defect set $S$, Steps 3–8 build edge-disjoint matchings $M_c$ for all
colours $c$ outside $C_{\mathrm{final}}$, and Step 9 bounds the degrees of the remaining
hypergraph $H_{\mathrm{final}}$.

## Main definitions

* `famV`: the family $\mathcal V$ of Step 2.
* `realPart`: the edges of $H$ in a set of indices of $H_{\mathrm{reg}}$.

The construction itself, `exists_final`, is in `Assembly/CoreSteps.lean`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The family $\mathcal V$ of Step 2** (Kang–Kelly–Kühn–Methuku–Osthus, (11.2) in the proof
of Theorem 1.1). Let $V$ be a finite set with $n = |V|$, let $H$ and $L$ be hypergraphs on $V$,
let $\varphi$ assign to every subset of $V$ a colour in $[n] = \{0, \dots, n - 1\}$, and let
$\varepsilon$ be a real number. With $G = H^{(2)}$ the graph formed by the edges of $H$ with
exactly two vertices, $U = \{v \in V : d_G(v) \ge (1 - \varepsilon) n\}$, and
$V(\varphi^{-1}(i)) = \bigcup \{e \in L : \varphi(e) = i\}$ the vertex set of the colour class
of $i$ in $L$,

$$\mathcal V = \{U, V\} \cup \{U \cup V(\varphi^{-1}(i)) : i \in [n]\} \cup
\{U \setminus V(\varphi^{-1}(i)) : i \in [n]\}.$$

In the paper $L = H_{\mathrm{med}} \cup H_{\mathrm{large}}$ and $\varphi$ is the colouring of
Step 1.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* ((11.2) in Section 11)][kang2023efl]. -/
noncomputable def famV (H HL : Finset (Finset V)) (φ : Finset V → Fin (Fintype.card V))
    (ε : ℝ) : Finset (Finset V) :=
  {nearFullVerts id H ε, univ} ∪
    univ.image (fun i => nearFullVerts id H ε ∪ covered id (colorClass HL φ i)) ∪
      univ.image (fun i => nearFullVerts id H ε \ covered id (colorClass HL φ i))

theorem nearFullVerts_mem_famV (H HL : Finset (Finset V)) (φ : Finset V → Fin (Fintype.card V))
    (ε : ℝ) : nearFullVerts id H ε ∈ famV H HL φ ε := by
  simp [famV]

theorem univ_mem_famV (H HL : Finset (Finset V)) (φ : Finset V → Fin (Fintype.card V))
    (ε : ℝ) : (univ : Finset V) ∈ famV H HL φ ε := by
  simp [famV]

theorem union_mem_famV (H HL : Finset (Finset V)) (φ : Finset V → Fin (Fintype.card V))
    (ε : ℝ) (i : Fin (Fintype.card V)) :
    nearFullVerts id H ε ∪ covered id (colorClass HL φ i) ∈ famV H HL φ ε := by
  simp only [famV, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inr ⟨i, rfl⟩)

theorem sdiff_mem_famV (H HL : Finset (Finset V)) (φ : Finset V → Fin (Fintype.card V))
    (ε : ℝ) (i : Fin (Fintype.card V)) :
    nearFullVerts id H ε \ covered id (colorClass HL φ i) ∈ famV H HL φ ε := by
  simp only [famV, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr ⟨i, rfl⟩

-- $|\mathcal V| \le 2n + 2$.
theorem card_famV_le (H HL : Finset (Finset V)) (φ : Finset V → Fin (Fintype.card V))
    (ε : ℝ) : (famV H HL φ ε).card ≤ 2 * Fintype.card V + 2 := by
  unfold famV
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
  have h1 : ({nearFullVerts id H ε, univ} : Finset (Finset V)).card ≤ 2 := Finset.card_le_two
  have h2 := Finset.card_image_le (s := (univ : Finset (Fin (Fintype.card V))))
    (f := fun i => nearFullVerts id H ε ∪ covered id (colorClass HL φ i))
  have h3 := Finset.card_image_le (s := (univ : Finset (Fin (Fintype.card V))))
    (f := fun i => nearFullVerts id H ε \ covered id (colorClass HL φ i))
  simp only [Finset.card_univ, Fintype.card_fin] at h2 h3
  omega

-- **Real edges.** The edges $e$ of $H$ with `inl e` in a set of indices of $H_{\mathrm{reg}}$.
noncomputable def realPart (N : Finset (Finset V ⊕ (V × ℕ))) : Finset (Finset V) :=
  N.preimage Sum.inl Sum.inl_injective.injOn

omit [Fintype V] [DecidableEq V] in
@[simp] theorem mem_realPart {N : Finset (Finset V ⊕ (V × ℕ))} {f : Finset V} :
    f ∈ realPart N ↔ Sum.inl f ∈ N := by
  simp [realPart]

omit [Fintype V] [DecidableEq V] in
-- The real edges of a matching of $H_{\mathrm{reg}}$ form a matching, covering a subset.
theorem IsMatchingFam.realPart {N : Finset (Finset V ⊕ (V × ℕ))} (h : IsMatchingFam regEdge N) :
    IsMatchingFam id (realPart N) := by
  intro e he f hf hef
  exact h (mem_realPart.1 (Finset.mem_coe.1 he)) (mem_realPart.1 (Finset.mem_coe.1 hf))
    fun h' => hef (Sum.inl_injective h')

omit [Fintype V] in
theorem covered_realPart_subset (N : Finset (Finset V ⊕ (V × ℕ))) :
    covered id (realPart N) ⊆ covered regEdge N := by
  intro v hv
  obtain ⟨f, hf, hvf⟩ := mem_covered.1 hv
  exact mem_covered.2 ⟨_, mem_realPart.1 hf, hvf⟩

-- **Absorbers after deleting a sparse set of edges** (Observation 7.3).
theorem IsAbsorber.of_subset_degree_le {H 𝒱 R R' : Finset (Finset V)} {ρ γ ξ ε α : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hH : IsLinear H) (h : IsAbsorber id H 𝒱 R ρ γ ξ ε)
    (hR' : R' ⊆ R) (hdeg : ∀ v, (degree (R \ R') v : ℝ) ≤ α * Fintype.card V) :
    IsAbsorber id H 𝒱 R' ρ (γ + α) ξ ε :=
  (obs_7_3 ρ hρ γ hγ ξ hξ ε hε V (Finset V) id H 𝒱 R hH h).2 α R' hR' hdeg

omit [Fintype V] in
-- A colour class of a proper colouring is a matching.
theorem IsProperEdgeColoring.isMatchingFam_colorClass {α : Type*} [DecidableEq α]
    {HL : Finset (Finset V)} {φ : Finset V → α} (hφ : IsProperEdgeColoring HL φ) (c : α) :
    IsMatchingFam id (colorClass HL φ c) := by
  intro e he f hf hef
  rw [Finset.mem_coe, mem_colorClass] at he hf
  rw [Function.onFun, id, id, Finset.disjoint_iff_inter_eq_empty]
  by_contra hne
  exact hφ e he.1 f hf.1 hef (Finset.nonempty_iff_ne_empty.2 hne) (he.2.trans hf.2.symm)

omit [Fintype V] [DecidableEq V] in
-- Colour classes of distinct colours are disjoint.
theorem disjoint_colorClass {α : Type*} [DecidableEq α] {HL : Finset (Finset V)}
    {φ : Finset V → α} {c d : α} (hcd : c ≠ d) :
    Disjoint (colorClass HL φ c) (colorClass HL φ d) := by
  rw [Finset.disjoint_left]
  intro e hc hd
  exact hcd ((mem_colorClass.1 hc).2.symm.trans (mem_colorClass.1 hd).2)

omit [Fintype V] in
-- The degree of a union of matchings is at most the number of matchings.
theorem degree_biUnion_le_card {α : Type*} (I : Finset α)
    (M : α → Finset (Finset V)) (hm : ∀ c ∈ I, IsMatchingFam id (M c)) (v : V) :
    degree (I.biUnion M) v ≤ I.card := by
  classical
  unfold degree
  rw [Finset.filter_biUnion]
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ c ∈ I, ((M c).filter fun e => v ∈ e).card ≤ ∑ _c ∈ I, 1 :=
        Finset.sum_le_sum fun c hc => (hm c hc).degree_le_one v
    _ = I.card := by simp

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
