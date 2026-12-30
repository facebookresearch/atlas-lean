/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Preorder.Finite

/-! # Greedy reconstruction of zero-root perfect phylogenies

Greedy most-frequent-mutation splitting recovers a zero-root perfect phylogeny:
carrier sets of mutations, eligible mutations, greedy runs as cluster families,
edges and most recent common ancestors in a cluster family, state assignments,
zero-root perfect phylogenies and MRCA placement of mutations.

Main result: `greedy_isZeroRootPerfectPhylogeny`.

Source: M. G. Jones et al., "Inference of single-cell phylogenies from lineage tracing data
using Cassiopeia", Genome Biology 21 (2020), 92, Methods, Definition 1, Lemma 1 and Theorem 1,
https://doi.org/10.1186/s13059-020-02000-8.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.GreedyPerfectPhylogenyWanted

open Cslib.Bioinformatics.Phylogenetics.Splits

/-- The cells in `A` carrying the character-state pair `q`. -/
def carriers {C S : Type} [DecidableEq S] {k : ℕ}
    (M : C → Fin k → S) (A : Finset C) (q : Fin k × S) : Finset C :=
  A.filter fun c => M c q.1 = q.2

/-- An edited state carried by some but not all cells of the current subset. -/
def IsEligible {C S : Type} [DecidableEq S] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) (A : Finset C) (q : Fin k × S) : Prop :=
  q.2 ≠ s₀ ∧ (carriers M A q).Nonempty ∧ carriers M A q ≠ A

/-- A complete greedy run, represented by its clusters. Identical rows give a star, which is
a single leaf on a singleton; otherwise a most frequent eligible mutation splits the cells,
and both recursive outputs are joined under a new root. Maximizing ties are unrestricted. -/
inductive GreedyRun {C S : Type} [DecidableEq C] [DecidableEq S] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) : Finset C → Finset (Finset C) → Prop
  | star (A : Finset C) (hne : A.Nonempty)
      (hsame : ∀ c ∈ A, ∀ d ∈ A, M c = M d) :
      GreedyRun M s₀ A (insert A (A.image fun c => {c}))
  | split (A : Finset C) (q : Fin k × S) (H₁ H₂ : Finset (Finset C))
      (hq : IsEligible M s₀ A q)
      (hmax : ∀ q', IsEligible M s₀ A q' →
        (carriers M A q').card ≤ (carriers M A q).card)
      (h₁ : GreedyRun M s₀ (carriers M A q) H₁)
      (h₂ : GreedyRun M s₀ (A \ carriers M A q) H₂) :
      GreedyRun M s₀ A (insert A (H₁ ∪ H₂))

/-- The directed edge from the parent cluster `P` to its immediate child `D`. -/
def IsEdge {C : Type} (H : Finset (Finset C)) (P D : Finset C) : Prop :=
  P ∈ H ∧ D ∈ H ∧ D ⊂ P ∧ ∀ E ∈ H, D ⊂ E → P ⊆ E

/-- `D` is the most recent common ancestor of the nonempty leaf set `A`. -/
def IsMrca {C : Type} (H : Finset (Finset C)) (A D : Finset C) : Prop :=
  A.Nonempty ∧ D ∈ H ∧ A ⊆ D ∧ ∀ E ∈ H, A ⊆ E → D ⊆ E

/-- States on the cluster vertices: the root is unedited, leaves have the matrix rows, an
edited character keeps its state at every descendant, and each mutation arises on at most
one directed edge. Multiple mutations may label the same edge. -/
def ValidStates {C S : Type} [Fintype C] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) (H : Finset (Finset C))
    (σ : Finset C → Fin k → S) : Prop :=
  (∀ i, σ Finset.univ i = s₀) ∧
    (∀ c i, σ {c} i = M c i) ∧
    (∀ P ∈ H, ∀ D ∈ H, D ⊆ P → ∀ i, σ P i ≠ s₀ → σ D i = σ P i) ∧
    ∀ (q : Fin k × S), q.2 ≠ s₀ → ∀ P D P' D',
      IsEdge H P D → σ P q.1 = s₀ → σ D q.1 = q.2 →
      IsEdge H P' D' → σ P' q.1 = s₀ → σ D' q.1 = q.2 → P = P' ∧ D = D'

/-- A zero-root perfect phylogeny for the matrix `M` with unedited state `s₀`: `H` is a
hierarchy on the cells (`IsHierarchy Finset.univ H`), and some assignment `σ` of states to its
clusters satisfies `ValidStates M s₀ H σ` (the root unedited, the leaves the rows of `M`, an
edited character keeping its state at every descendant, each mutation arising on at most one
edge). The nodes are clusters, leaves are singletons, and edges are immediate strict
inclusions, so internal nodes have at least two children and there is no edge above the root. -/
def IsZeroRootPerfectPhylogeny {C S : Type} [Fintype C] [DecidableEq C] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) (H : Finset (Finset C)) : Prop :=
  IsHierarchy Finset.univ H ∧ ∃ σ, ValidStates M s₀ H σ

/-- Each observed mutation is placed on the edge above its carriers' MRCA. -/
def MrcaPlacement {C S : Type} [Fintype C] [DecidableEq S] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) (H : Finset (Finset C))
    (σ : Finset C → Fin k → S) : Prop :=
  ∀ (q : Fin k × S), q.2 ≠ s₀ → (carriers M Finset.univ q).Nonempty →
    ∃ P D, IsEdge H P D ∧ IsMrca H (carriers M Finset.univ q) D ∧
      σ P q.1 = s₀ ∧ σ D q.1 = q.2

section

variable {C S : Type} [DecidableEq S] {k : ℕ}

/-- Membership in a carrier set. -/
private theorem mem_carriers {M : C → Fin k → S} {A : Finset C} {q : Fin k × S} {x : C} :
    x ∈ carriers M A q ↔ x ∈ A ∧ M x q.1 = q.2 :=
  Finset.mem_filter

variable (M : C → Fin k → S) (s₀ : S)

/-- Carriers in `A` lie in `A`. -/
private theorem carriers_subset (A : Finset C) (q : Fin k × S) : carriers M A q ⊆ A :=
  Finset.filter_subset _ _

/-- Carriers in `A` are among the whole-matrix carriers. -/
private theorem carriers_subset_univ [Fintype C] (A : Finset C) (q : Fin k × S) :
    carriers M A q ⊆ carriers M Finset.univ q :=
  Finset.filter_subset_filter _ (Finset.subset_univ A)

/-- On a superset of the whole-matrix carriers, carriers are the whole-matrix ones. -/
private theorem carriers_eq_of_subset [Fintype C] (A : Finset C) (q : Fin k × S)
    (hsub : carriers M Finset.univ q ⊆ A) :
    carriers M A q = carriers M Finset.univ q :=
  subset_antisymm (carriers_subset_univ M A q) fun _ hx =>
    mem_carriers.mpr ⟨hsub hx, (mem_carriers.mp hx).2⟩

open scoped Classical in
/-- The state of a cluster: the edited state whose carriers cover it, else unedited. -/
private noncomputable def sigma [Fintype C] (D : Finset C) (i : Fin k) : S :=
  if h : ∃ s : S, s ≠ s₀ ∧ D ⊆ carriers M Finset.univ (i, s) then Classical.choose h
  else s₀

/-- A cluster whose assigned state is edited lies in the carriers of that state. -/
private theorem sigma_subset [Fintype C] (D : Finset C) (i : Fin k) (hne : sigma M s₀ D i ≠ s₀) :
    D ⊆ carriers M Finset.univ (i, sigma M s₀ D i) := by
  unfold sigma at hne ⊢
  split_ifs at hne ⊢ with h
  · exact (Classical.choose_spec h).2
  · exact absurd rfl hne

/-- A nonempty cluster covered by the carrier set of an edited state takes that state. -/
private theorem sigma_of_subset [Fintype C] (D : Finset C) (i : Fin k) (s : S)
    (hne : D.Nonempty) (hsub : D ⊆ carriers M Finset.univ (i, s)) (hs : s ≠ s₀) :
    sigma M s₀ D i = s := by
  obtain ⟨x, hx⟩ := hne
  have h : ∃ s' : S, s' ≠ s₀ ∧ D ⊆ carriers M Finset.univ (i, s') := ⟨s, hs, hsub⟩
  rw [sigma, dite_eq_left h]
  exact (mem_carriers.mp ((Classical.choose_spec h).2 hx)).2.symm.trans
    (mem_carriers.mp (hsub hx)).2

/-- Singletons take their matrix row. -/
private theorem sigma_leaf [Fintype C] (c : C) (i : Fin k) : sigma M s₀ {c} i = M c i := by
  by_cases h : sigma M s₀ {c} i = s₀
  · by_contra hne
    exact hne (sigma_of_subset M s₀ {c} i _ (Finset.singleton_nonempty c)
      (by simp [mem_carriers]) fun hc => hne (h.trans hc.symm))
  · exact (mem_carriers.mp (sigma_subset M s₀ {c} i h (Finset.mem_singleton_self c))).2.symm

/-- An edited state of a cluster persists to its nonempty subclusters. -/
private theorem sigma_persist [Fintype C] (P D : Finset C) (i : Fin k)
    (hDne : D.Nonempty) (hDP : D ⊆ P) (hne : sigma M s₀ P i ≠ s₀) :
    sigma M s₀ D i = sigma M s₀ P i :=
  sigma_of_subset M s₀ D i _ hDne (hDP.trans (sigma_subset M s₀ P i hne)) hne

/-- A cluster strictly below the root has a parent edge. -/
private theorem parent_exists [Fintype C]
    (H : Finset (Finset C)) (hier : IsHierarchy Finset.univ H) (O : Finset C)
    (hOH : O ∈ H) (hss : O ⊂ Finset.univ) : ∃ P, IsEdge H P O := by
  classical
  have hne : (H.filter fun E => O ⊂ E).Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨hier.1, hss⟩⟩
  obtain ⟨P, hP⟩ := Finset.exists_minimal hne
  obtain ⟨hPH, hOP⟩ := Finset.mem_filter.mp hP.prop
  refine ⟨P, hPH, hOH, hOP, fun E hE hOE => ?_⟩
  rcases hier.2.2.2 P hPH E hE with hPE | hEP | hdis
  · exact hPE
  · exact hP.le_of_le (Finset.mem_filter.mpr ⟨hE, hOE⟩) hEP
  · obtain ⟨x, hx⟩ := (hier.2.1 O hOH).1
    exact (Finset.disjoint_left.mp hdis (hOP.subset hx) (hOE.subset hx)).elim

/-- Each carrier sits below a transition edge for its mutation. -/
private theorem transition_edge [Fintype C]
    (H₀ : Finset (Finset C)) (σ₀ : Finset C → Fin k → S)
    (hier : IsHierarchy Finset.univ H₀) (valid : ValidStates M s₀ H₀ σ₀)
    (q : Fin k × S) (hne₀ : q.2 ≠ s₀) (c : C) (hc : c ∈ carriers M Finset.univ q) :
    ∃ Q' P', P' ∈ H₀ ∧ c ∈ P' ∧ P' ⊆ carriers M Finset.univ q ∧ σ₀ P' q.1 = q.2 ∧
      IsEdge H₀ Q' P' ∧ σ₀ Q' q.1 = s₀ := by
  classical
  obtain ⟨hroot, hleaf, hpersist, _⟩ := valid
  have hsing (x : C) : ({x} : Finset C) ∈ H₀ := hier.2.2.1 x (Finset.mem_univ x)
  have hneF : (H₀.filter fun E => c ∈ E ∧ σ₀ E q.1 = q.2).Nonempty :=
    ⟨{c}, Finset.mem_filter.mpr ⟨hsing c, Finset.mem_singleton_self c,
      (hleaf c q.1).trans (mem_carriers.mp hc).2⟩⟩
  obtain ⟨P', hP', hmax⟩ := Finset.exists_max_image _ (fun E => E.card) hneF
  obtain ⟨hP'H, hcP', hσP'⟩ := Finset.mem_filter.mp hP'
  have hP'une : P' ≠ Finset.univ := fun heq =>
    hne₀ (hσP'.symm.trans (heq ▸ hroot q.1))
  obtain ⟨Q', hedge⟩ :=
    parent_exists H₀ hier P' hP'H ((Finset.subset_univ P').ssubset_of_ne hP'une)
  refine ⟨Q', P', hP'H, hcP', fun d hd => ?_, hσP', hedge, ?_⟩
  · have hσd := hpersist P' hP'H {d} (hsing d) (Finset.singleton_subset_iff.mpr hd) q.1
      (hσP'.trans_ne hne₀)
    exact mem_carriers.mpr ⟨Finset.mem_univ d, (hleaf d q.1).symm.trans (hσd.trans hσP')⟩
  · by_contra hcon
    obtain ⟨hQ'H, _, hP'Q', _⟩ := hedge
    have hσQ' := (hpersist Q' hQ'H P' hP'H hP'Q'.subset q.1 hcon).symm.trans hσP'
    exact (Finset.card_lt_card hP'Q').not_ge
      (hmax Q' (Finset.mem_filter.mpr ⟨hQ'H, hP'Q'.subset hcP', hσQ'⟩))

/-- If the matrix admits a zero-root perfect phylogeny, some hierarchy on the cells contains
the nonempty whole-matrix carriers of every edited state, each strictly below the root. -/
private theorem phy_carriers_mem [Fintype C] [DecidableEq C]
    (hphy : ∃ H, IsZeroRootPerfectPhylogeny M s₀ H) :
    ∃ H₀, IsHierarchy Finset.univ H₀ ∧ ∀ q : Fin k × S, q.2 ≠ s₀ →
      (carriers M Finset.univ q).Nonempty →
        carriers M Finset.univ q ∈ H₀ ∧ carriers M Finset.univ q ⊂ Finset.univ := by
  obtain ⟨H₀, hier, σ₀, valid⟩ := hphy
  refine ⟨H₀, hier, fun q hne₀ ⟨c, hc⟩ => ?_⟩
  obtain ⟨Q', P', hP'H, _, hP'O, hσP', hedge, hσQ'⟩ :=
    transition_edge M s₀ H₀ σ₀ hier valid q hne₀ c hc
  have hOP' : carriers M Finset.univ q = P' := by
    refine subset_antisymm (fun c' hc' => ?_) hP'O
    obtain ⟨Q'', P'', _, hc'P'', _, hσP'', hedge'', hσQ''⟩ :=
      transition_edge M s₀ H₀ σ₀ hier valid q hne₀ c' hc'
    rwa [(valid.2.2.2 q hne₀ Q' P' Q'' P'' hedge hσQ' hσP' hedge'' hσQ'' hσP'').2]
  exact hOP' ▸ ⟨hP'H, hedge.2.2.1.trans_subset (Finset.subset_univ Q')⟩

/-- Distinct rows yield an eligible mutation. -/
private theorem eligible_of_ne (A : Finset C) (c d : C)
    (hc : c ∈ A) (hd : d ∈ A) (hne : M c ≠ M d) : ∃ q, IsEligible M s₀ A q := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have key : ∀ x ∈ A, ∀ y ∈ A, M y i ≠ M x i → M x i ≠ s₀ → ∃ q, IsEligible M s₀ A q :=
    fun x hx y hy hyx hx₀ => ⟨(i, M x i), hx₀, ⟨x, mem_carriers.mpr ⟨hx, rfl⟩⟩,
      fun hA => hyx (mem_carriers.mp (hA.superset hy)).2⟩
  by_cases hci : M c i = s₀
  · exact key d hd c hc hi fun hdi => hi (hci.trans hdi.symm)
  · exact key c hc d hd hi.symm hci

/-- A most frequent eligible mutation exists. -/
private theorem exists_max_eligible (A : Finset C) (hex : ∃ q, IsEligible M s₀ A q) :
    ∃ q, IsEligible M s₀ A q ∧
      ∀ q', IsEligible M s₀ A q' → (carriers M A q').card ≤ (carriers M A q).card := by
  let freq (q : Fin k × S) := (carriers M A q).card
  have hfin : (freq '' {q | IsEligible M s₀ A q}).Finite := by
    apply (Set.finite_le_nat A.card).subset
    rintro _ ⟨q, _, rfl⟩
    exact Finset.card_le_card (carriers_subset M A q)
  obtain ⟨q, hq⟩ := Set.Finite.exists_maximalFor' freq _ hfin hex
  exact ⟨q, hq.prop, fun _ hq' => hq.le hq'⟩

/-- Greedy splitting completes on every nonempty subset. -/
private theorem greedy_complete [DecidableEq C] (A : Finset C) (hA : A.Nonempty) :
    ∃ H, GreedyRun M s₀ A H := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hsame : ∀ c ∈ A, ∀ d ∈ A, M c = M d
    · exact ⟨_, .star A hA hsame⟩
    · push Not at hsame
      obtain ⟨c, hc, d, hd, hne⟩ := hsame
      obtain ⟨q, hq, hmax⟩ := exists_max_eligible M s₀ A (eligible_of_ne M s₀ A c d hc hd hne)
      have hss : carriers M A q ⊂ A := (carriers_subset M A q).ssubset_of_ne hq.2.2
      obtain ⟨H₁, h₁⟩ := ih _ hss hq.2.1
      obtain ⟨H₂, h₂⟩ := ih _ (Finset.sdiff_ssubset hss.subset hq.2.1)
        (Finset.sdiff_nonempty.mpr hss.not_superset)
      exact ⟨_, .split A q H₁ H₂ hq hmax h₁ h₂⟩

/-- Greedy clusters form a hierarchy on the split subset. -/
private theorem run_hierarchy [DecidableEq C] (A : Finset C) (H : Finset (Finset C))
    (h : GreedyRun M s₀ A H) : IsHierarchy A H := by
  induction h with
  | star A hne hsame =>
    have h := isHierarchy_completion hne (F := ∅) (by simp) (by simp)
    rwa [Finset.empty_union] at h
  | split A q H₁ H₂ hq hmax h₁ h₂ IH₁ IH₂ =>
    have hO : carriers M A q ⊆ A := carriers_subset M A q
    have hsub₁ : ∀ D ∈ H₁, D ⊆ A := fun D hD => (IH₁.2.1 D hD).2.trans hO
    have hsub₂ : ∀ D ∈ H₂, D ⊆ A := fun D hD => (IH₂.2.1 D hD).2.trans Finset.sdiff_subset
    have hdis : ∀ D ∈ H₁, ∀ E ∈ H₂, Disjoint D E := fun D hD E hE =>
      Finset.disjoint_sdiff.mono (IH₁.2.1 D hD).2 (IH₂.2.1 E hE).2
    refine ⟨Finset.mem_insert_self _ _, ?_, fun x hx => ?_, ?_⟩ <;>
      simp only [Finset.mem_insert, Finset.mem_union]
    · rintro D (rfl | hD | hD)
      · exact ⟨hq.2.1.mono hO, subset_rfl⟩
      · exact ⟨(IH₁.2.1 D hD).1, hsub₁ D hD⟩
      · exact ⟨(IH₂.2.1 D hD).1, hsub₂ D hD⟩
    · by_cases hxO : x ∈ carriers M A q
      · exact .inr (.inl (IH₁.2.2.1 x hxO))
      · exact .inr (.inr (IH₂.2.2.1 x (Finset.mem_sdiff.mpr ⟨hx, hxO⟩)))
    · rintro D (rfl | hD | hD) E (rfl | hE | hE)
      · exact .inl subset_rfl
      · exact .inr (.inl (hsub₁ E hE))
      · exact .inr (.inl (hsub₂ E hE))
      · exact .inl (hsub₁ D hD)
      · exact IH₁.2.2.2 D hD E hE
      · exact .inr (.inr (hdis D hD E hE))
      · exact .inl (hsub₂ D hD)
      · exact .inr (.inr (hdis E hE D hD).symm)
      · exact IH₂.2.2.2 D hD E hE

/-- If the matrix admits a zero-root perfect phylogeny, the nonempty whole-matrix carriers
of an edited state that lie in `A` are clusters of every greedy run on `A`. -/
private theorem carriers_mem_run [Fintype C] [DecidableEq C]
    (hphy : ∃ H, IsZeroRootPerfectPhylogeny M s₀ H)
    (A : Finset C) (H : Finset (Finset C)) (h : GreedyRun M s₀ A H)
    (q : Fin k × S) (hne₀ : q.2 ≠ s₀) (hOne : (carriers M Finset.univ q).Nonempty)
    (hsub : carriers M Finset.univ q ⊆ A) : carriers M Finset.univ q ∈ H := by
  obtain ⟨H₀, hier, hmem⟩ := phy_carriers_mem M s₀ hphy
  induction h with
  | star A hne hsame =>
    obtain ⟨x, hx⟩ := hOne
    have hOA : carriers M Finset.univ q = A := subset_antisymm hsub fun y hy =>
      mem_carriers.mpr ⟨Finset.mem_univ y,
        (congrFun (hsame y hy x (hsub hx)) q.1).trans (mem_carriers.mp hx).2⟩
    exact Finset.mem_insert.mpr (.inl hOA)
  | split A q' H₁ H₂ hq hmax h₁ h₂ IH₁ IH₂ =>
    have hO' := carriers_subset_univ M A q'
    rw [Finset.mem_insert, Finset.mem_union]
    rcases hier.2.2.2 _ (hmem q hne₀ hOne).1 _ (hmem q' hq.1 (hq.2.1.mono hO')).1
      with hOO | hOO | hdis
    · exact .inr (.inl (IH₁ fun x hx =>
        mem_carriers.mpr ⟨hsub hx, (mem_carriers.mp (hOO hx)).2⟩))
    · by_cases hOA : carriers M Finset.univ q = A
      · exact .inl hOA
      · have heq := carriers_eq_of_subset M A q hsub
        have hle := hmax q ⟨hne₀, heq ▸ hOne, heq ▸ hOA⟩
        rw [heq] at hle
        rw [← Finset.eq_of_subset_of_card_le (hO'.trans hOO) hle]
        exact .inr (.inl (run_hierarchy M s₀ _ _ h₁).1)
    · exact .inr (.inr (IH₂ fun x hx => Finset.mem_sdiff.mpr
        ⟨hsub hx, fun hx' => Finset.disjoint_left.mp hdis hx (hO' hx')⟩))

/-- If the matrix admits a zero-root perfect phylogeny, the root cluster is unedited. -/
private theorem sigma_eq_root [Fintype C] [DecidableEq C]
    (hphy : ∃ H, IsZeroRootPerfectPhylogeny M s₀ H) (i : Fin k) :
    sigma M s₀ Finset.univ i = s₀ := by
  obtain ⟨_, hier, hmem⟩ := phy_carriers_mem M s₀ hphy
  by_contra hne
  have hsub := sigma_subset M s₀ Finset.univ i hne
  exact (hmem (i, _) hne ((hier.2.1 _ hier.1).1.mono hsub)).2.not_superset hsub

/-- If the whole-matrix carriers of an edited mutation `q` form a cluster of `H` whenever they
are nonempty, then the nonempty child `D` of an edge of `H` from `P`, along which `sigma M s₀`
takes character `q.1` from unedited to `q.2`, is the whole-matrix carrier set of `q`. -/
private theorem edge_child_eq_carriers [Fintype C] (H : Finset (Finset C))
    (q : Fin k × S) (hq : q.2 ≠ s₀)
    (hOH : (carriers M Finset.univ q).Nonempty → carriers M Finset.univ q ∈ H)
    (P D : Finset C) (hDne : D.Nonempty) (hedge : IsEdge H P D)
    (hσP : sigma M s₀ P q.1 = s₀) (hσD : sigma M s₀ D q.1 = q.2) :
    D = carriers M Finset.univ q := by
  obtain ⟨_, _, hDP, himm⟩ := hedge
  have hDO : D ⊆ carriers M Finset.univ q := by
    have h := sigma_subset M s₀ D q.1 (hσD.trans_ne hq)
    rwa [hσD] at h
  by_contra hne
  have hPO := himm _ (hOH (hDne.mono hDO)) (hDO.ssubset_of_ne hne)
  exact hq ((sigma_of_subset M s₀ P q.1 q.2 (hDne.mono hDP.subset) hPO hq).symm.trans hσP)

/-- If the matrix admits a zero-root perfect phylogeny, every complete greedy run on all cells
admits valid states with MRCA placement. -/
private theorem run_valid_placement [Fintype C] [DecidableEq C]
    (hphy : ∃ H, IsZeroRootPerfectPhylogeny M s₀ H)
    (H : Finset (Finset C)) (hrun : GreedyRun M s₀ Finset.univ H) :
    ∃ σ, ValidStates M s₀ H σ ∧ MrcaPlacement M s₀ H σ := by
  have hr := run_hierarchy M s₀ Finset.univ H hrun
  have hmemO : ∀ q : Fin k × S, q.2 ≠ s₀ → (carriers M Finset.univ q).Nonempty →
      carriers M Finset.univ q ∈ H := fun q hq hOne =>
    carriers_mem_run M s₀ hphy Finset.univ H hrun q hq hOne (Finset.subset_univ _)
  refine ⟨sigma M s₀, ⟨sigma_eq_root M s₀ hphy, sigma_leaf M s₀, fun P _ D hD hDP i =>
    sigma_persist M s₀ P D i (hr.2.1 D hD).1 hDP, ?_⟩, ?_⟩
  · intro q hq P D P' D' hedge hσP hσD hedge' hσP' hσD'
    have hchild := edge_child_eq_carriers M s₀ H q hq (hmemO q hq)
    obtain rfl : D = D' := (hchild P D (hr.2.1 D hedge.2.1).1 hedge hσP hσD).trans
      (hchild P' D' (hr.2.1 D' hedge'.2.1).1 hedge' hσP' hσD').symm
    obtain ⟨hPH, _, hDP, himm⟩ := hedge
    obtain ⟨hP'H, _, hDP', himm'⟩ := hedge'
    exact ⟨subset_antisymm (himm P' hP'H hDP') (himm' P hPH hDP), rfl⟩
  · intro q hq hOne
    obtain ⟨_, _, hmem⟩ := phy_carriers_mem M s₀ hphy
    have hOH := hmemO q hq hOne
    have hσO : sigma M s₀ (carriers M Finset.univ q) q.1 = q.2 :=
      sigma_of_subset M s₀ _ q.1 q.2 hOne subset_rfl hq
    obtain ⟨P, hedge⟩ := parent_exists H hr _ hOH (hmem q hq hOne).2
    refine ⟨P, _, hedge, ⟨hOne, hOH, subset_rfl, fun _ _ h => h⟩, ?_, hσO⟩
    by_contra hP
    have hPO := sigma_subset M s₀ P q.1 hP
    rw [← sigma_persist M s₀ P _ q.1 hOne hedge.2.2.1.subset hP, hσO] at hPO
    exact hedge.2.2.1.not_superset hPO

end

/-- If a finite, nonempty set of cells with a complete multistate character matrix admits a
zero-root perfect phylogeny, greedy most-frequent-mutation splitting completes, and every
completed run is a zero-root perfect phylogeny when observed mutations are placed immediately
above the MRCA of their carriers. In particular, every observed mutation of
maximum whole-matrix frequency labels an edge out of the root of some perfect phylogeny.

The hierarchy representation retains nonbinary stars and distinct cells with identical rows.
The root has no stem edge; consequently a universally carried edited state is excluded by
the hypothesis that a zero-root perfect phylogeny exists. Unobserved states need no placement.

Source: M. G. Jones et al., "Inference of single-cell phylogenies from lineage tracing data
using Cassiopeia", Genome Biology 21 (2020), 92, Methods, Definition 1, Lemma 1 and Theorem 1,
https://doi.org/10.1186/s13059-020-02000-8. -/
public theorem greedy_isZeroRootPerfectPhylogeny {C S : Type}
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq S] (k : ℕ)
    (M : C → Fin k → S) (s₀ : S)
    (hphy : ∃ H, IsZeroRootPerfectPhylogeny M s₀ H) :
    (∃ H, GreedyRun M s₀ Finset.univ H) ∧
      (∀ H, GreedyRun M s₀ Finset.univ H →
        IsHierarchy Finset.univ H ∧
          ∃ σ, ValidStates M s₀ H σ ∧ MrcaPlacement M s₀ H σ) ∧
      ∀ (q : Fin k × S), q.2 ≠ s₀ → (carriers M Finset.univ q).Nonempty →
        (∀ (q' : Fin k × S), q'.2 ≠ s₀ →
          (carriers M Finset.univ q').card ≤ (carriers M Finset.univ q).card) →
        ∃ H σ D, IsHierarchy Finset.univ H ∧ ValidStates M s₀ H σ ∧
          IsEdge H Finset.univ D ∧ IsMrca H (carriers M Finset.univ q) D ∧
            σ Finset.univ q.1 = s₀ ∧ σ D q.1 = q.2
    := by
  have hpart2 : ∀ H, GreedyRun M s₀ Finset.univ H →
      IsHierarchy Finset.univ H ∧
        ∃ σ, ValidStates M s₀ H σ ∧ MrcaPlacement M s₀ H σ := fun H hrun =>
    ⟨run_hierarchy M s₀ Finset.univ H hrun, run_valid_placement M s₀ hphy H hrun⟩
  refine ⟨greedy_complete M s₀ _ Finset.univ_nonempty, hpart2, fun q hq hOne hmax => ?_⟩
  obtain ⟨_, _, hmem⟩ := phy_carriers_mem M s₀ hphy
  have hOss := (hmem q hq hOne).2
  obtain ⟨H₁, h₁⟩ := greedy_complete M s₀ (carriers M Finset.univ q) hOne
  obtain ⟨H₂, h₂⟩ := greedy_complete M s₀ (Finset.univ \ carriers M Finset.univ q)
    (Finset.sdiff_nonempty.mpr hOss.not_superset)
  obtain ⟨hier, σ, hvalid, hplace⟩ := hpart2 _ (.split Finset.univ q H₁ H₂
    ⟨hq, hOne, hOss.ne⟩ (fun q' hq' => hmax q' hq'.1) h₁ h₂)
  obtain ⟨P, D, hedge, hmrca, _, hσD⟩ := hplace q hq hOne
  have hOP : carriers M Finset.univ q ⊂ P := hmrca.2.2.1.trans_ssubset hedge.2.2.1
  obtain rfl : P = Finset.univ := by
    have hPH := hedge.1
    rw [Finset.mem_insert, Finset.mem_union] at hPH
    rcases hPH with hP | hP | hP
    · exact hP
    · exact absurd ((run_hierarchy M s₀ _ _ h₁).2.1 P hP).2 hOP.not_superset
    · obtain ⟨x, hx⟩ := hOne
      have hx' := ((run_hierarchy M s₀ _ _ h₂).2.1 P hP).2 (hOP.subset hx)
      exact absurd hx (Finset.mem_sdiff.mp hx').2
  exact ⟨_, σ, D, hier, hvalid, hedge, hmrca, hvalid.1 q.1, hσD⟩

end WantedExt.Biology.GreedyPerfectPhylogenyWanted
