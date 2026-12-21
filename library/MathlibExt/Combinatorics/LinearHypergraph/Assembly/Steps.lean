/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Assembly.Constants
public import MathlibExt.Combinatorics.LinearHypergraph.Assembly.Coverage
import MathlibExt.Combinatorics.LinearHypergraph.Assembly.Basic

/-!
# Steps 3–7 of the proof of the Erdős–Faber–Lovász theorem

Steps 3–7 of the proof of Theorem 1.1 in Section 11 of D. Y. Kang, T. Kelly, D. Kühn,
A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198
(2023), 537–618 (arXiv:2101.04698): choosing the colour sets, and extending colour classes to
matchings by Lemma 7.12, Lemma 7.11, Lemma 8.2 (on the regularised multi-hypergraph
$H_{\mathrm{reg}}$) and Lemma 8.3. Each lemma is applied at fixed constants (`Lemma712At`,
…), and its matchings, indexed by `Fin k` or a finite type, are moved to a set of colours.

## Main results

* `exists_colourSets`: Step 3, the colour sets $C_{\mathrm{main}}$ and $C_{\mathrm{buff}}$.
* `exists_difficultMatchings`: Step 4.
* `exists_hmMatchings`: Step 5.
* `exists_mainMatchings`: Step 6.
* `exists_buffMatchings`: Step 7.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {H : Finset (Finset V)}

/-! ### Step 3 -/

-- **Step 3: colour sets.** Let $B, L$ be disjoint sets of colours with
-- $|B| + D + D' \le |\alpha|$. There are disjoint sets $C_{\mathrm{main}}, C_{\mathrm{buff}}$
-- disjoint from $B$, of sizes $D$ and $D'$, with $L \subseteq C_{\mathrm{main}}$ if
-- $|L| \le D$.
theorem exists_colourSets {α : Type*} [Fintype α] (B L : Finset α) (D D' : ℕ)
    (hB : B.card + D + D' ≤ Fintype.card α) (hLB : Disjoint L B) :
    ∃ Cm Cb : Finset α, Disjoint Cm B ∧ Disjoint Cb B ∧ Disjoint Cm Cb ∧ Cm.card = D ∧
      Cb.card = D' ∧ (L.card ≤ D → L ⊆ Cm) := by
  classical
  set A := univ \ B with hA
  have hAc : A.card = Fintype.card α - B.card := by
    rw [hA, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hLA : L ⊆ A := fun c hc =>
    Finset.mem_sdiff.2 ⟨Finset.mem_univ _, Finset.disjoint_left.1 hLB hc⟩
  have hDA : D ≤ A.card := by omega
  obtain ⟨Cm, hLCm, hCmA, hCmc⟩ : ∃ Cm, (L.card ≤ D → L ⊆ Cm) ∧ Cm ⊆ A ∧ Cm.card = D := by
    by_cases hL : L.card ≤ D
    · obtain ⟨Cm, h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq hLA hL hDA
      exact ⟨Cm, fun _ => h1, h2, h3⟩
    · obtain ⟨Cm, -, h2, h3⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset A)
        (Nat.zero_le D) hDA
      exact ⟨Cm, fun h => absurd h hL, h2, h3⟩
  have hD'A : D' ≤ (A \ Cm).card := by
    rw [Finset.card_sdiff_of_subset hCmA]
    omega
  obtain ⟨Cb, -, hCbA, hCbc⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset _)
    (Nat.zero_le D') hD'A
  have hdisjA : ∀ X ⊆ A, Disjoint X B := fun X hX =>
    Finset.disjoint_left.2 fun c hc hcB => (Finset.mem_sdiff.1 (hX hc)).2 hcB
  refine ⟨Cm, Cb, hdisjA Cm hCmA, hdisjA Cb (hCbA.trans Finset.sdiff_subset), ?_, hCmc, hCbc,
    hLCm⟩
  exact Finset.disjoint_left.2 fun c hcm hcb => (Finset.mem_sdiff.1 (hCbA hcb)).2 hcm

/-! ### Step 4 -/

-- **Step 4: extending the difficult colour class (Lemma 7.12).** Let $H$ be linear with
-- edges of size at least two, and let every colour $c \in C_d$ have a colour class $\{e_c\}$
-- consisting of one huge edge. Then $H$ is $n$-edge-colourable, or every colour $c \in C_d$ has a
-- matching $M_c \subseteq H$ with $\varphi^{-1}(c) \subseteq M_c$, all other edges of $M_c$ in
-- $G = H^{(2)}$, covering $V^{(n-1)}(H)$ and all except at most five vertices of
-- $V^{(n-2)}(H)$ (D1).
theorem exists_difficultMatchings {β : ℝ} (h712 : Lemma712At β (Fintype.card V))
    (hH : IsLinear H) (h2 : ∀ e ∈ H, 2 ≤ e.card) {α : Type*} [DecidableEq α]
    (HL : Finset (Finset V)) (φ : Finset V → α) (Cd : Finset α)
    (hd : ∀ c ∈ Cd, ∃ e ∈ H, β * Fintype.card V / 4 ≤ (e.card : ℝ) ∧ colorClass HL φ c = {e}) :
    EdgeColorable H (Fintype.card V) ∨ ∃ Md : α → Finset (Finset V), ∀ c ∈ Cd,
      Md c ⊆ H ∧ IsMatchingFam id (Md c) ∧ colorClass HL φ c ⊆ Md c ∧
      (∀ f ∈ Md c, f ∉ colorClass HL φ c → f ∈ twoEdges id H) ∧
      degEq H (Fintype.card V - 1) ⊆ covered id (Md c) ∧
      (degEq H (Fintype.card V - 2) \ covered id (Md c)).card ≤ 5 := by
  by_cases hcol : EdgeColorable H (Fintype.card V)
  · exact Or.inl hcol
  refine Or.inr ?_
  have hex : ∀ c ∈ Cd, ∃ M : Finset (Finset V), M ⊆ H ∧ IsMatchingFam id M ∧
      colorClass HL φ c ⊆ M ∧ (∀ f ∈ M, f ∉ colorClass HL φ c → f ∈ twoEdges id H) ∧
      degEq H (Fintype.card V - 1) ⊆ covered id M ∧
      (degEq H (Fintype.card V - 2) \ covered id M).card ≤ 5 := by
    intro c hc
    obtain ⟨e, he, hβ, hcls⟩ := hd c hc
    rcases h712 V rfl H hH h2 e he hβ with ⟨M, hMH, heM, hMd, hM2, hM1, hM5⟩ | h
    · refine ⟨M, hMH, hMd, ?_, fun f hf hfc => ?_, ?_, ?_⟩
      · rw [hcls]; exact Finset.singleton_subset_iff.2 heM
      · have hfe : f ≠ e := fun h => hfc (by rw [hcls, h]; exact Finset.mem_singleton_self e)
        rw [twoEdges_id]
        exact Finset.mem_filter.2 ⟨hMH hf, hM2 f hf hfe⟩
      · intro w hw; rw [covered]; exact hM1 hw
      · rw [covered]; exact hM5
    · exact absurd h hcol
  choose! Md hMd using hex
  exact ⟨Md, hMd⟩

/-! ### Step 5 -/

-- **Step 5: extending the classes of huge and medium colours (Lemma 7.11).** Lemma 7.11 at
-- $((\rho, \varepsilon), \gamma, \xi)$, for matchings $N_c$, $c \in C$, indexed by a set of
-- colours with $|C| \le \gamma n$.
theorem exists_hmMatchings {ρ ε γ ξ : ℝ} (h711 : Lemma711At (ρ, ε) γ ξ (Fintype.card V))
    (hH : IsLinear H) {R : Finset (Finset V)} {S : Finset V} (hR : R ⊆ twoEdges id H)
    (hS : S ⊆ nearFullVerts id H ε)
    (hSc : (1 - 10 * ε) * Fintype.card V < (nearFullVerts id H ε).card →
      (γ + ε) * Fintype.card V < (S.card : ℝ))
    {α : Type*} (C : Finset α) (hC : (C.card : ℝ) ≤ γ * Fintype.card V)
    (N0 : α → Finset (Finset V)) (hN0 : ∀ c ∈ C, N0 c ⊆ H ∧ IsMatchingFam id (N0 c))
    (hN0d : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → Disjoint (N0 c) (N0 d))
    (habs : ∀ c ∈ C, AbsorbableBySmallness id H (N0 c) R S ρ ε γ ξ ∨
      (AbsorbableByTypicality id H (N0 c) R S ρ ε γ ξ ∧ ¬ IsDifficult id H ε (N0 c))) :
    ∃ M : α → Finset (Finset V),
      (∀ c ∈ C, M c ⊆ H ∧ IsMatchingFam id (M c) ∧ N0 c ⊆ M c ∧ M c \ N0 c ⊆ R) ∧
      (∀ c ∈ C, ∀ d ∈ C, c ≠ d → Disjoint (M c) (M d)) ∧
      (((nearFullVerts id H ε).card : ℝ) ≤ (1 - 10 * ε) * Fintype.card V →
        PerfectCoverageOn id C M (nearFullVerts id H ε)) ∧
      ((1 - 10 * ε) * Fintype.card V < (nearFullVerts id H ε).card →
        NearlyPerfectCoverageOn id C M (nearFullVerts id H ε) S) := by
  classical
  set e := C.equivFin
  set N : Fin C.card → Finset (Finset V) := fun i => N0 (e.symm i).1 with hN
  have hsys : IsMatchingSystem id H N := by
    refine ⟨fun i => hN0 _ (e.symm i).2, fun i j hij => ?_⟩
    refine hN0d _ (e.symm i).2 _ (e.symm j).2 fun h => hij ?_
    exact e.symm.injective (Subtype.ext h)
  obtain ⟨N', hN'sys, hN'ext, hPC, hNPC⟩ := h711 V rfl H hH R hR S hS hSc C.card hC N hsys
    fun i => habs _ (e.symm i).2
  refine ⟨pullFam C e N', fun c hc => ?_, fun c hc d hd hcd => ?_, fun h => ?_, fun h => ?_⟩
  · rw [pullFam_of_mem e N' hc]
    have h1 := hN'ext (e ⟨c, hc⟩)
    have h0 : N (e ⟨c, hc⟩) = N0 c := by simp [hN]
    rw [h0] at h1
    exact ⟨(hN'sys.1 _).1, (hN'sys.1 _).2, h1.1, h1.2⟩
  · rw [pullFam_of_mem e N' hc, pullFam_of_mem e N' hd]
    refine hN'sys.2 fun h => hcd ?_
    have := congrArg Subtype.val (e.injective h)
    exact this
  · exact (hPC h).pullFam e
  · exact (hNPC h).pullFam e

/-! ### Step 6 -/

-- The edges of $H$ as indices of $H_{\mathrm{reg}}$.
def inlFam (M : Finset (Finset V)) : Finset (Finset V ⊕ (V × ℕ)) :=
  M.map Function.Embedding.inl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem mem_inlFam {M : Finset (Finset V)} {j : Finset V ⊕ (V × ℕ)} :
    j ∈ inlFam M ↔ ∃ f ∈ M, Sum.inl f = j := by
  simp [inlFam]

omit [Fintype V] [DecidableEq V] in
theorem inl_mem_inlFam {M : Finset (Finset V)} {f : Finset V} :
    (Sum.inl f : Finset V ⊕ (V × ℕ)) ∈ inlFam M ↔ f ∈ M := by
  simp [inlFam]

omit [Fintype V] in
/-- The vertex set of `inlFam M` is that of $M$. -/
private theorem covered_regEdge_inlFam (M : Finset (Finset V)) :
    covered regEdge (inlFam M) = covered id M := by
  ext v
  simp [mem_covered, inlFam]

/-- Moving a family to a set of colours does not change the union. -/
private theorem biUnion_pullFam {α ι' β : Type*} [DecidableEq α] [DecidableEq β] [Fintype ι']
    {C : Finset α} (e : ↥C ≃ ι') (N : ι' → Finset β) :
    C.biUnion (pullFam C e N) = univ.biUnion N := by
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc, hj⟩
    rw [pullFam_of_mem e N hc] at hj
    exact ⟨_, hj⟩
  · rintro ⟨i, hj⟩
    refine ⟨(e.symm i).1, (e.symm i).2, ?_⟩
    rw [pullFam_of_mem e N (e.symm i).2]
    simpa using hj

-- **Step 6: extending the classes of the main colours (Lemma 8.2 on $H_{\mathrm{reg}}$).**
-- Lemma 8.2 at $((\varepsilon, \rho), \gamma, (r_1, \xi, \beta))$ for the multi-hypergraph
-- $H_{\mathrm{reg}}$, the sub-multi-hypergraph `s'`, and the matchings $N_c$, $c \in C$
-- ($|C| = D$), viewed in $H_{\mathrm{reg}}$.
theorem exists_mainMatchings {ε ρ γ ξ β : ℝ} {r₁ : ℕ}
    (h82 : Lemma82At (ε, ρ) γ (r₁, ξ, β) (Fintype.card V)) (hH : IsLinear H) (D : ℕ)
    (hD1 : (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) ≤ D) (hD2 : D ≤ Fintype.card V) (S : Finset V)
    (hS : S ⊆ nearFullVerts id H ε)
    (hSc : (1 - 2 * ε) * Fintype.card V < (nearFullVerts id H ε).card →
      D + γ * Fintype.card V ≤ (S.card : ℝ))
    (R 𝒱 : Finset (Finset V)) (hR : R ⊆ twoEdges id H) (hU𝒱 : nearFullVerts id H ε ∈ 𝒱)
    (huniv : univ ∈ 𝒱) (habs : IsAbsorber id H 𝒱 R ρ γ ξ ε)
    (s' : Finset (Finset V ⊕ (V × ℕ))) (hs' : s' ⊆ regIndex H)
    (hs'R : ∀ j ∈ s', regEdge j ∉ R ∧ (regEdge j).card ≤ r₁)
    (hs'deg : ∀ w, |(mdegree regEdge s' w : ℝ) - D| ≤ β * D)
    {α : Type*} (C : Finset α) (hC : C.card = D) (N0 : α → Finset (Finset V))
    (hN0 : ∀ c ∈ C, N0 c ⊆ H ∧ IsMatchingFam id (N0 c) ∧
      (∀ f ∈ N0 c, (Sum.inl f : Finset V ⊕ (V × ℕ)) ∉ s' ∧ f ∉ R) ∧
      ((covered id (N0 c)).card : ℝ) ≤ β * D)
    (hN0d : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → Disjoint (N0 c) (N0 d))
    (hmeet : ∀ j ∈ s',
      ((C.filter fun c => (regEdge j ∩ covered id (N0 c)).Nonempty).card : ℝ) ≤ β * D) :
    ∃ N : α → Finset (Finset V ⊕ (V × ℕ)),
      (∀ c ∈ C, N c ⊆ regIndex H ∧ IsMatchingFam regEdge (N c) ∧ inlFam (N0 c) ⊆ N c ∧
        ∀ j ∈ N c \ inlFam (N0 c), j ∈ s' ∨ regEdge j ∈ R) ∧
      (∀ c ∈ C, ∀ d ∈ C, c ≠ d → Disjoint (N c) (N d)) ∧
      (∀ w, (((C.biUnion N).filter fun j => regEdge j ∈ R ∧ w ∈ regEdge j).card : ℝ) ≤ γ * D ∧
        (((s'.filter fun j => w ∈ regEdge j) \ C.biUnion N).card : ℝ) ≤ γ * D) ∧
      (((nearFullVerts id H ε).card : ℝ) ≤ (1 - 2 * ε) * Fintype.card V →
        PerfectCoverageOn regEdge C N (nearFullVerts id H ε)) ∧
      ((1 - 2 * ε) * Fintype.card V < (nearFullVerts id H ε).card →
        NearlyPerfectCoverageOn regEdge C N (nearFullVerts id H ε) S) := by
  classical
  set e : ↥C ≃ Fin D := C.equivFinOfCardEq hC
  set M : Fin D → Finset (Finset V ⊕ (V × ℕ)) := fun i => inlFam (N0 (e.symm i).1) with hM
  have hU := nearFullVerts_regEdge_regIndex H ε
  have hsys : IsMatchingSystem regEdge (regIndex H \ s') M := by
    refine ⟨fun i => ⟨fun j hj => ?_, ?_⟩, fun i i' hii' => ?_⟩
    · obtain ⟨f, hf, rfl⟩ := mem_inlFam.1 hj
      obtain ⟨hsub, -, hnot, -⟩ := hN0 _ (e.symm i).2
      exact Finset.mem_sdiff.2 ⟨Finset.inl_mem_disjSum.2 (hsub hf), (hnot f hf).1⟩
    · intro j hj j' hj' hjj'
      obtain ⟨f, hf, rfl⟩ := mem_inlFam.1 (Finset.mem_coe.1 hj)
      obtain ⟨f', hf', rfl⟩ := mem_inlFam.1 (Finset.mem_coe.1 hj')
      exact (hN0 _ (e.symm i).2).2.1 (Finset.mem_coe.2 hf) (Finset.mem_coe.2 hf')
        fun h => hjj' (h ▸ rfl)
    · have hne : (e.symm i).1 ≠ (e.symm i').1 := fun h =>
        hii' (e.symm.injective (Subtype.ext h))
      have hd := hN0d _ (e.symm i).2 _ (e.symm i').2 hne
      exact Finset.disjoint_map _ |>.2 hd
  obtain ⟨N', hN'sys, hN'ext, hN'deg, hPC, hNPC⟩ := h82 D hD1 hD2 V rfl
    (Finset V ⊕ (V × ℕ)) regEdge (regIndex H) hH.isLinearFam_regIndex S (hU ▸ hS)
    (by rw [hU]; exact hSc) R 𝒱 (by rw [twoEdges_regEdge_regIndex]; exact hR) (hU ▸ hU𝒱) huniv
    (isAbsorber_regEdge_regIndex_iff.2 habs) s' hs' hs'R hs'deg M hsys
    (fun i j hj => by
      obtain ⟨f, hf, rfl⟩ := mem_inlFam.1 hj
      exact ((hN0 _ (e.symm i).2).2.2.1 f hf).2)
    (fun i => by rw [hM, covered_regEdge_inlFam]; exact (hN0 _ (e.symm i).2).2.2.2)
    (fun j hj => by
      refine le_trans ?_ (hmeet j hj)
      refine le_of_eq ?_
      congr 1
      refine Finset.card_bij (fun i _ => (e.symm i).1) (fun i hi => ?_) (fun i _ i' _ h => ?_)
        (fun c hc => ?_)
      · refine Finset.mem_filter.2 ⟨(e.symm i).2, ?_⟩
        have := (Finset.mem_filter.1 hi).2
        rwa [hM, covered_regEdge_inlFam] at this
      · exact e.symm.injective (Subtype.ext h)
      · obtain ⟨hcC, hne⟩ := Finset.mem_filter.1 hc
        refine ⟨e ⟨c, hcC⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        rw [hM]
        simp only [Equiv.symm_apply_apply, covered_regEdge_inlFam]
        exact hne)
  have hpull : ∀ c (hc : c ∈ C), inlFam (N0 c) = M (e ⟨c, hc⟩) := by
    intro c hc; simp [hM]
  rw [hU] at hPC hNPC
  refine ⟨pullFam C e N', fun c hc => ?_, fun c hc d hd hcd => ?_, fun w => ?_, fun h => ?_,
    fun h => ?_⟩
  · rw [pullFam_of_mem e N' hc, hpull c hc]
    have h1 := hN'ext (e ⟨c, hc⟩)
    exact ⟨(hN'sys.1 _).1, (hN'sys.1 _).2, h1.1, h1.2⟩
  · rw [pullFam_of_mem e N' hc, pullFam_of_mem e N' hd]
    refine hN'sys.2 fun h => hcd ?_
    exact congrArg Subtype.val (e.injective h)
  · rw [biUnion_pullFam]
    exact hN'deg w
  · exact (hPC h).pullFam e
  · exact (hNPC h).pullFam e

/-! ### Step 7 -/

-- **Step 7: extending the classes of the buffer colours (Lemma 8.3).** Lemma 8.3 at
-- $((\rho, \varepsilon), \gamma, (r_1, \xi))$, for matchings $N_c$, $c \in C$, indexed by a set
-- of colours with $\gamma D / 2 \le |C| \le \gamma D$.
theorem exists_buffMatchings {ρ ε γ ξ : ℝ} {r₁ : ℕ}
    (h83 : Lemma83At (ρ, ε) γ (r₁, ξ) (Fintype.card V)) (hH : IsLinear H) (D : ℕ)
    (hD1 : (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) ≤ D) (hD2 : D ≤ Fintype.card V)
    {α : Type} (C : Finset α) (hC1 : γ * D / 2 ≤ (C.card : ℝ))
    (hC2 : (C.card : ℝ) ≤ γ * D) (N0 : α → Finset (Finset V))
    (hN0 : ∀ c ∈ C, N0 c ⊆ H ∧ IsMatchingFam id (N0 c) ∧
      ((covered id (N0 c)).card : ℝ) ≤ γ * Fintype.card V / 2)
    (hN0d : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → Disjoint (N0 c) (N0 d))
    (R : Finset (Finset V)) (hR : R ⊆ twoEdges id H) (hRN : ∀ c ∈ C, Disjoint R (N0 c))
    (habs : IsAbsorber id H {univ, nearFullVerts id H ε} R ρ (10 * γ) ξ ε)
    (Hrem : Finset (Finset V)) (hHrem : Hrem ⊆ H) (hHremR : Disjoint Hrem R)
    (hHremN : ∀ c ∈ C, Disjoint Hrem (N0 c))
    (hdeg : ∀ v, (degree Hrem v : ℝ) ≤ γ ^ 2 * D / 20) (hcard : ∀ e ∈ Hrem, e.card ≤ r₁)
    (hmeet : ∀ e ∈ Hrem,
      ((C.filter fun c => (e ∩ covered id (N0 c)).Nonempty).card : ℝ) ≤ γ ^ 2 * D / 100)
    (S : Finset V) (hS : S ⊆ nearFullVerts id H ε)
    (hSc : (1 - 10 * ε) * Fintype.card V < (nearFullVerts id H ε).card →
      (γ + ε) * Fintype.card V < (S.card : ℝ)) :
    ∃ N : α → Finset (Finset V),
      (∀ c ∈ C, N c ⊆ H ∧ IsMatchingFam id (N c) ∧ N0 c ⊆ N c ∧ N c \ N0 c ⊆ Hrem ∪ R) ∧
      (∀ c ∈ C, ∀ d ∈ C, c ≠ d → Disjoint (N c) (N d)) ∧
      Hrem ⊆ C.biUnion (fun c => N c \ N0 c) ∧
      (((nearFullVerts id H ε).card : ℝ) ≤ (1 - 10 * ε) * Fintype.card V →
        PerfectCoverageOn id C N (nearFullVerts id H ε)) ∧
      ((1 - 10 * ε) * Fintype.card V < (nearFullVerts id H ε).card →
        NearlyPerfectCoverageOn id C N (nearFullVerts id H ε) S) := by
  classical
  set M : ↥C → Finset (Finset V) := fun c => N0 c.1 with hM
  have hsys : IsMatchingSystem id H M := by
    refine ⟨fun c => ⟨(hN0 c.1 c.2).1, (hN0 c.1 c.2).2.1⟩, fun c d hcd => ?_⟩
    exact hN0d c.1 c.2 d.1 d.2 fun h => hcd (Subtype.ext h)
  have hcardC : Fintype.card ↥C = C.card := Fintype.card_coe C
  have hU : univ.biUnion M = C.biUnion N0 := by
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hM]
    exact ⟨fun ⟨c, hc⟩ => ⟨c.1, c.2, hc⟩, fun ⟨c, hc, hf⟩ => ⟨⟨c, hc⟩, hf⟩⟩
  have hRsub : R ⊆ twoEdges id H \ univ.biUnion M := by
    intro f hf
    refine Finset.mem_sdiff.2 ⟨hR hf, fun h => ?_⟩
    rw [hU] at h
    obtain ⟨c, hc, hfc⟩ := Finset.mem_biUnion.1 h
    exact Finset.disjoint_left.1 (hRN c hc) hf hfc
  have hHremsub : Hrem ⊆ H \ (R ∪ univ.biUnion M) := by
    intro f hf
    refine Finset.mem_sdiff.2 ⟨hHrem hf, fun h => ?_⟩
    rcases Finset.mem_union.1 h with h | h
    · exact Finset.disjoint_left.1 hHremR hf h
    · rw [hU] at h
      obtain ⟨c, hc, hfc⟩ := Finset.mem_biUnion.1 h
      exact Finset.disjoint_left.1 (hHremN c hc) hf hfc
  obtain ⟨N', hN'sys, hN'ext, hcov1, hcov2, hPC, hNPC⟩ := h83 D hD1 hD2 V rfl H hH ↥C
    (by rw [hcardC]; exact hC1) (by rw [hcardC]; exact hC2) M hsys
    (fun c => (hN0 c.1 c.2).2.2) R hRsub habs Hrem hHremsub hdeg hcard
    (fun e he => by
      refine le_trans (le_of_eq ?_) (hmeet e he)
      congr 1
      refine Finset.card_bij (fun c _ => c.1) (fun c hc => ?_) (fun c _ d _ h => Subtype.ext h)
        (fun c hc => ?_)
      · exact Finset.mem_filter.2 ⟨c.2, (Finset.mem_filter.1 hc).2⟩
      · obtain ⟨hcC, hne⟩ := Finset.mem_filter.1 hc
        exact ⟨⟨c, hcC⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩, rfl⟩)
    S hS hSc
  set e : ↥C ≃ ↥C := Equiv.refl _
  refine ⟨pullFam C e N', fun c hc => ?_, fun c hc d hd hcd => ?_, fun f hf => ?_, fun h => ?_,
    fun h => ?_⟩
  · rw [pullFam_of_mem e N' hc]
    refine ⟨(hN'sys.1 _).1, (hN'sys.1 _).2, (hN'ext ⟨c, hc⟩ : N0 c ⊆ N' ⟨c, hc⟩), fun f hf => ?_⟩
    exact hcov2 (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hf⟩)
  · rw [pullFam_of_mem e N' hc, pullFam_of_mem e N' hd]
    exact hN'sys.2 fun h => hcd (congrArg Subtype.val h)
  · obtain ⟨c, -, hfc⟩ := Finset.mem_biUnion.1 (hcov1 hf)
    refine Finset.mem_biUnion.2 ⟨c.1, c.2, ?_⟩
    rw [pullFam_of_mem e N' c.2]
    exact hfc
  · exact (hPC h).pullFam e
  · exact (hNPC h).pullFam e

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
