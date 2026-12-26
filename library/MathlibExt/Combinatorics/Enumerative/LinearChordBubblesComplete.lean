/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.LinearChordBubbles
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generating functions and limiting bubble density in linear chord diagrams

This file proves the three remaining theorems from Donovan Young, *Counting Bubbles in Linear
Chord Diagrams*, Journal of Integer Sequences 27 (2024), Article 24.4.2:

1. `MetaMathlibExt.bubbleCount_formal_contour_integral` (Theorem 1): expresses $B_{n,p}$ via
   the coefficients of the rational generating function $G(s, w, y) \in \mathbb{Q}[[s, w, y]]$.
2. `MetaMathlibExt.bubbleCount_formal_laplace_closed_form` (Corollary 2): gives the closed-form
   formal Laplace integrand in $\mathbb{Q}[[t, w, y]]$ for $B_{n,p}$ ($n \ge 1$).
3. `MetaMathlibExt.tendsto_bubbleCount_density` (Theorem 6): proves the limiting bubble-size
   density as $n \to \infty$ along $p_n / (n - 1) \to x \in (0, 2]$.

The proofs proceed via an explicit inclusion-exclusion formula for $B_{n,p}$ over non-adjacent
sets of interior short chords, an algebraic simplification and partial-fraction decomposition
of $G(s, w, y)$, and an elementary tail-dominated convergence argument for the limiting density.
-/

namespace MetaMathlibExt

@[expose] public section

namespace LinearChordBubblesComplete

open Finset

/-! ### Part 1: Inclusion-exclusion formula for `bubbleCount n p` -/

/-- The number of linear chord diagrams on `2k` vertices, `D k = (2k)! / (2^k k!)`. -/
private noncomputable def D (k : ℕ) : ℚ :=
  ((2 * k).factorial : ℚ) / (2 ^ k * k.factorial)

private theorem D_zero : D 0 = 1 := by
  simp [D]

private theorem D_succ (k : ℕ) : D (k + 1) = (2 * k + 1 : ℚ) * D k := by
  unfold D
  have h1 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
  rw [h1, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
  push_cast
  have hpos : (2 : ℚ) ^ k * (k.factorial : ℚ) ≠ 0 := by positivity
  have hpos1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hpos, hpos1]
  ring

private theorem D_pos (k : ℕ) : 0 < D k := by
  unfold D
  positivity

private abbrev DiagramMap (n : ℕ) := Fin (2 * n) → Fin (2 * n)

private def diagrams (n : ℕ) : Finset (DiagramMap n) :=
  univ.filter (IsLinearChordDiagram n)

private theorem diagram_iff_cycleType {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    IsLinearChordDiagram n π ↔ π.cycleType = Multiset.replicate n 2 := by
  have hsum := π.sum_cycleType
  constructor
  · intro h
    have hs : π.supportFinset = univ :=
      eq_univ_of_forall fun i => Equiv.Perm.mem_supportFinset_iff.mpr (h i).1
    have hpow : π ^ 2 = 1 := Equiv.ext fun i => (h i).2
    have htype := Equiv.Perm.cycleType_of_pow_prime_eq_one hpow
    rw [htype, hs] at hsum
    simp at hsum
    rwa [show π.cycleType.card = n by omega] at htype
  · intro h
    have hpow : π ^ 2 = 1 := Equiv.Perm.pow_prime_eq_one_iff.mpr fun c hc =>
      Multiset.eq_of_mem_replicate (h ▸ hc)
    have hs : π.supportFinset = univ := by
      apply eq_univ_of_card
      simp [← hsum, h, mul_comm]
    intro i
    exact ⟨Equiv.Perm.mem_supportFinset_iff.mp (hs ▸ mem_univ i), DFunLike.congr_fun hpow i⟩

private theorem card_diagrams (n : ℕ) : ((diagrams n).card : ℚ) = D n := by
  classical
  by_cases hn : n = 0
  · subst hn
    have hcard : (diagrams 0).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨fun i => Fin.elim0 i, ?_⟩
      ext σ
      simp only [diagrams, mem_filter, mem_univ, true_and, mem_singleton, IsLinearChordDiagram]
      constructor
      · intro _; ext i; exact Fin.elim0 i
      · rintro rfl i; exact Fin.elim0 i
    simp [hcard, D_zero]
  · let perms := univ.filter fun π : Equiv.Perm (Fin (2 * n)) =>
      π.cycleType = Multiset.replicate n 2
    have hcard : perms.card = (diagrams n).card := by
      apply card_nbij (fun π : Equiv.Perm (Fin (2 * n)) => (π : Fin (2 * n) → Fin (2 * n)))
      · intro π hπ
        exact mem_filter.mpr ⟨mem_univ _, (diagram_iff_cycleType π).mpr (mem_filter.mp hπ).2⟩
      · exact fun _ _ _ _ h => DFunLike.coe_injective h
      · intro σ hσ
        have hd := (mem_filter.mp hσ).2
        let π := Function.Involutive.toPerm σ (fun i => (hd i).2)
        exact ⟨π, mem_filter.mpr ⟨mem_univ _, (diagram_iff_cycleType π).mp hd⟩, rfl⟩
    have h : perms.card * (2 ^ n * n.factorial) = (2 * n).factorial := by
      simpa [perms, Multiset.toFinset_replicate, Multiset.mem_replicate, hn, mul_comm n 2] using
        Equiv.Perm.card_of_cycleType_mul_eq (Fin (2 * n)) (Multiset.replicate n 2)
    rw [← hcard, D]
    apply (eq_div_iff (by positivity)).mpr
    exact_mod_cast h

/-- A short chord recorded by its left endpoint. -/
private def Edge {n : ℕ} (σ : DiagramMap n) (i : ℕ) : Prop :=
  ∃ hi : i < 2 * n, (σ ⟨i, hi⟩ : ℕ) = i + 1

private instance {n : ℕ} (σ : DiagramMap n) (i : ℕ) : Decidable (Edge σ i) := by
  unfold Edge; infer_instance

private theorem edge_at_right {n i : ℕ} {σ : DiagramMap n} (hD : IsLinearChordDiagram n σ)
    (hi : i + 1 < 2 * n) : Edge σ i ↔ (σ ⟨i + 1, hi⟩ : ℕ) = i := by
  constructor
  · rintro ⟨_, h⟩
    have h1 : σ ⟨i, by omega⟩ = ⟨i + 1, hi⟩ := Fin.ext h
    exact congrArg Fin.val (show σ ⟨i + 1, hi⟩ = ⟨i, by omega⟩ by rw [← h1, (hD _).2])
  · intro h
    have h1 : σ ⟨i + 1, hi⟩ = ⟨i, by omega⟩ := Fin.ext h
    refine ⟨by omega, congrArg Fin.val (show σ ⟨i, by omega⟩ = ⟨i + 1, hi⟩ by
      rw [← h1, (hD _).2])⟩

private theorem edges_disjoint {n i : ℕ} {σ : DiagramMap n} (hD : IsLinearChordDiagram n σ)
    (hi : i + 1 < 2 * n) (he : Edge σ i) : ¬Edge σ (i + 1) := by
  have h := (edge_at_right hD hi).mp he
  rintro ⟨_, he'⟩
  omega

private theorem no_last_edge {n i : ℕ} (σ : DiagramMap n) (hi : 2 * n ≤ i + 1) :
    ¬Edge σ i := by
  rintro ⟨h, he⟩
  have := (σ ⟨i, h⟩).isLt
  omega

private theorem isShortChordVertex_iff {n : ℕ} {σ : DiagramMap n} (hD : IsLinearChordDiagram n σ)
    (i : Fin (2 * n)) :
    IsShortChordVertex σ i ↔ ((0 < (i : ℕ) ∧ Edge σ ((i : ℕ) - 1)) ∨ Edge σ (i : ℕ)) := by
  unfold IsShortChordVertex
  constructor
  · rintro (h | h)
    · left
      have hpos : 0 < (i : ℕ) := by omega
      refine ⟨hpos, ?_⟩
      have hi' : ((i : ℕ) - 1) + 1 < 2 * n := by have := i.isLt; omega
      rw [edge_at_right hD hi']
      have heq : (⟨((i : ℕ) - 1) + 1, hi'⟩ : Fin (2 * n)) = i := Fin.ext (by dsimp; omega)
      rw [heq]; omega
    · right
      exact ⟨i.isLt, h.symm⟩
  · rintro (⟨hpos, he⟩ | ⟨_, he⟩)
    · left
      have hi' : ((i : ℕ) - 1) + 1 < 2 * n := by have := i.isLt; omega
      have hr := (edge_at_right hD hi').mp he
      have heq : (⟨((i : ℕ) - 1) + 1, hi'⟩ : Fin (2 * n)) = i := Fin.ext (by dsimp; omega)
      rw [heq] at hr
      omega
    · right; exact he.symm

/-- A set of left endpoints of pairwise disjoint short chords in `Fin (2 * n)`. -/
private def IsValidEdgeSet (n : ℕ) (T : Finset ℕ) : Prop :=
  (∀ i ∈ T, i + 1 < 2 * n) ∧ (∀ i ∈ T, ∀ j ∈ T, i < j → i + 1 < j)

private def HasAllEdges {n : ℕ} (T : Finset ℕ) (σ : DiagramMap n) : Prop :=
  ∀ i ∈ T, Edge σ i

private instance {n : ℕ} (T : Finset ℕ) : DecidablePred (HasAllEdges (n := n) T) := fun σ => by
  unfold HasAllEdges; infer_instance

/-- The number of linear chord diagrams on `2n` vertices containing a given valid set `T`
of `|T|` disjoint short chords is `D (n - |T|)`. -/
private theorem card_diagrams_hasAllEdges {n : ℕ} {T : Finset ℕ} (hT : IsValidEdgeSet n T) :
    T.card ≤ n ∧ (((diagrams n).filter (HasAllEdges T)).card : ℚ) = D (n - T.card) := by
  classical
  let used : Finset (Fin (2 * n)) :=
    univ.filter fun v : Fin (2 * n) => (v : ℕ) ∈ T ∨ (0 < (v : ℕ) ∧ (v : ℕ) - 1 ∈ T)
  have hused_card : used.card = 2 * T.card := by
    let leftV : Finset (Fin (2 * n)) := univ.filter fun v => (v : ℕ) ∈ T
    let rightV : Finset (Fin (2 * n)) := univ.filter fun v => 0 < (v : ℕ) ∧ (v : ℕ) - 1 ∈ T
    have hunion : used = leftV ∪ rightV := by
      ext v; simp [used, leftV, rightV]
    have hdisj : Disjoint leftV rightV := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have h1 : (v : ℕ) ∈ T := (mem_filter.mp hv1).2
      have h2 : 0 < (v : ℕ) ∧ (v : ℕ) - 1 ∈ T := (mem_filter.mp hv2).2
      have := hT.2 ((v : ℕ) - 1) h2.2 (v : ℕ) h1 (by omega)
      omega
    have hleft : leftV.card = T.card := by
      apply card_nbij (fun v : Fin (2 * n) => (v : ℕ))
      · intro v hv; exact (mem_filter.mp hv).2
      · intro a _ b _ h; exact Fin.ext h
      · intro i hi
        have hlt := hT.1 i hi
        exact ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
    have hright : rightV.card = T.card := by
      apply card_nbij (fun v : Fin (2 * n) => (v : ℕ) - 1)
      · intro v hv; exact (mem_filter.mp hv).2.2
      · intro a ha b hb h
        dsimp at h
        have ha' := (mem_filter.mp ha).2.1
        have hb' := (mem_filter.mp hb).2.1
        exact Fin.ext (by omega)
      · intro i hi
        have hlt := hT.1 i hi
        refine ⟨⟨i + 1, hlt⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by simpa using hi⟩,
          by simp⟩
    rw [hunion, card_union_of_disjoint hdisj, hleft, hright]; omega
  have hle : T.card ≤ n := by
    have h := card_le_univ used
    simp only [Fintype.card_fin] at h
    omega
  refine ⟨hle, ?_⟩
  let rem : Finset (Fin (2 * n)) := univ \ used
  have hrem_card : rem.card = 2 * (n - T.card) := by
    rw [card_sdiff_of_subset (subset_univ used), card_univ, Fintype.card_fin, hused_card]; omega
  let e : Fin (2 * (n - T.card)) ≃ {v : Fin (2 * n) // v ∈ rem} :=
    (Fintype.equivFinOfCardEq (by simp [hrem_card])).symm
  have hcard_eq : ((diagrams n).filter (HasAllEdges T)).card = (diagrams (n - T.card)).card := by
    apply card_nbij
      (fun σ : DiagramMap n => fun i : Fin (2 * (n - T.card)) =>
        if h : σ (e i).1 ∈ rem then e.symm ⟨σ (e i).1, h⟩ else i)
    · intro σ hσ
      obtain ⟨hσd, hσe⟩ := mem_filter.mp hσ
      have hD : IsLinearChordDiagram n σ := (mem_filter.mp hσd).2
      have hmem : ∀ v ∈ rem, σ v ∈ rem := by
        intro v hv
        have hv_not : v ∉ used := (mem_sdiff.mp hv).2
        refine mem_sdiff.mpr ⟨mem_univ _, fun hsu => ?_⟩
        rcases (mem_filter.mp hsu).2 with h1 | ⟨hpos, h2⟩
        · have hlt := hT.1 (σ v : ℕ) h1
          have hedge := hσe (σ v : ℕ) h1
          have hσsv : (σ (σ v) : ℕ) = (σ v : ℕ) + 1 := by
            simpa using hedge.choose_spec
          rw [(hD v).2] at hσsv
          apply hv_not
          refine mem_filter.mpr ⟨mem_univ _, Or.inr ⟨by omega, ?_⟩⟩
          have : (v : ℕ) - 1 = (σ v : ℕ) := by omega
          rwa [this]
        · have hlt := hT.1 ((σ v : ℕ) - 1) h2
          have hedge := hσe ((σ v : ℕ) - 1) h2
          have hr := (edge_at_right hD hlt).mp hedge
          have heq : (⟨((σ v : ℕ) - 1) + 1, hlt⟩ : Fin (2 * n)) = σ v :=
            Fin.ext (by dsimp; omega)
          rw [heq, (hD v).2] at hr
          apply hv_not
          refine mem_filter.mpr ⟨mem_univ _, Or.inl ?_⟩
          rwa [hr]
      refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
      have h1 : σ (e i).1 ∈ rem := hmem _ (e i).2
      have h2 : σ (σ (e i).1) ∈ rem := hmem _ h1
      constructor
      · simp only [h1, ↓reduceDIte]
        intro heq
        have := congrArg (fun x => (e x).1) heq
        simp only [Equiv.apply_symm_apply] at this
        exact (hD (e i).1).1 this
      · simp only [h1, ↓reduceDIte, Equiv.apply_symm_apply, (hD (e i).1).2, (e i).2]
        exact e.symm_apply_apply i
    · intro σ₁ hσ₁ σ₂ hσ₂ heq
      obtain ⟨hσ₁d, hσ₁e⟩ := mem_filter.mp hσ₁
      obtain ⟨hσ₂d, hσ₂e⟩ := mem_filter.mp hσ₂
      have hD₁ := (mem_filter.mp hσ₁d).2
      have hD₂ := (mem_filter.mp hσ₂d).2
      funext v
      by_cases hv : v ∈ rem
      · let i := e.symm ⟨v, hv⟩
        have hei : (e i).1 = v := by simp [i]
        have hfun := congrFun heq i
        have hmem1 : σ₁ (e i).1 ∈ rem := by
          rw [hei]
          refine mem_sdiff.mpr ⟨mem_univ _, fun hsu => ?_⟩
          have hv_not := (mem_sdiff.mp hv).2
          rcases (mem_filter.mp hsu).2 with h1 | ⟨hpos, h2⟩
          · have hedge := hσ₁e (σ₁ v : ℕ) h1
            have hσsv : (σ₁ (σ₁ v) : ℕ) = (σ₁ v : ℕ) + 1 := by simpa using hedge.choose_spec
            rw [(hD₁ v).2] at hσsv
            exact hv_not (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨by omega, by
              have : (v : ℕ) - 1 = (σ₁ v : ℕ) := by omega
              rwa [this]⟩⟩)
          · have hlt := hT.1 ((σ₁ v : ℕ) - 1) h2
            have hr := (edge_at_right hD₁ hlt).mp (hσ₁e ((σ₁ v : ℕ) - 1) h2)
            have h' : (⟨((σ₁ v : ℕ) - 1) + 1, hlt⟩ : Fin (2 * n)) = σ₁ v :=
              Fin.ext (by dsimp; omega)
            rw [h', (hD₁ v).2] at hr
            exact hv_not (mem_filter.mpr ⟨mem_univ _, Or.inl (by rwa [hr])⟩)
        have hmem2 : σ₂ (e i).1 ∈ rem := by
          rw [hei]
          refine mem_sdiff.mpr ⟨mem_univ _, fun hsu => ?_⟩
          have hv_not := (mem_sdiff.mp hv).2
          rcases (mem_filter.mp hsu).2 with h1 | ⟨hpos, h2⟩
          · have hedge := hσ₂e (σ₂ v : ℕ) h1
            have hσsv : (σ₂ (σ₂ v) : ℕ) = (σ₂ v : ℕ) + 1 := by simpa using hedge.choose_spec
            rw [(hD₂ v).2] at hσsv
            exact hv_not (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨by omega, by
              have : (v : ℕ) - 1 = (σ₂ v : ℕ) := by omega
              rwa [this]⟩⟩)
          · have hlt := hT.1 ((σ₂ v : ℕ) - 1) h2
            have hr := (edge_at_right hD₂ hlt).mp (hσ₂e ((σ₂ v : ℕ) - 1) h2)
            have h' : (⟨((σ₂ v : ℕ) - 1) + 1, hlt⟩ : Fin (2 * n)) = σ₂ v :=
              Fin.ext (by dsimp; omega)
            rw [h', (hD₂ v).2] at hr
            exact hv_not (mem_filter.mpr ⟨mem_univ _, Or.inl (by rwa [hr])⟩)
        simp only [hmem1, hmem2, ↓reduceDIte] at hfun
        have := congrArg (fun x => (e x).1) hfun
        simpa [hei] using this
      · have hvu : v ∈ used := by
          by_contra hnu; exact hv (mem_sdiff.mpr ⟨mem_univ _, hnu⟩)
        rcases (mem_filter.mp hvu).2 with h1 | ⟨hpos, h2⟩
        · have he1 := (hσ₁e (v : ℕ) h1).choose_spec
          have he2 := (hσ₂e (v : ℕ) h1).choose_spec
          exact Fin.ext (by simpa using he1.trans he2.symm)
        · have hlt := hT.1 ((v : ℕ) - 1) h2
          have hr1 := (edge_at_right hD₁ hlt).mp (hσ₁e ((v : ℕ) - 1) h2)
          have hr2 := (edge_at_right hD₂ hlt).mp (hσ₂e ((v : ℕ) - 1) h2)
          have h' : (⟨((v : ℕ) - 1) + 1, hlt⟩ : Fin (2 * n)) = v := Fin.ext (by dsimp; omega)
          rw [h'] at hr1 hr2
          exact Fin.ext (hr1.trans hr2.symm)
    · intro τ hτ
      have hDτ : IsLinearChordDiagram (n - T.card) τ := (mem_filter.mp hτ).2
      let σ : DiagramMap n := fun v =>
        if hv : v ∈ rem then (e (τ (e.symm ⟨v, hv⟩))).1
        else if h1 : (v : ℕ) ∈ T then ⟨(v : ℕ) + 1, hT.1 (v : ℕ) h1⟩
        else ⟨(v : ℕ) - 1, by have := v.isLt; omega⟩
      have hσ_rem : ∀ v : Fin (2 * n), (hv : v ∈ rem) →
          σ v = (e (τ (e.symm ⟨v, hv⟩))).1 := fun v hv => by
        simp [σ, hv]
      have hσ_left : ∀ v : Fin (2 * n), (h1 : (v : ℕ) ∈ T) →
          σ v = ⟨(v : ℕ) + 1, hT.1 (v : ℕ) h1⟩ := by
        intro v h1
        have hnr : v ∉ rem := by
          simp [rem, used, h1]
        simp [σ, hnr, h1]
      have hσ_right : ∀ v : Fin (2 * n), (hpos : 0 < (v : ℕ)) → (h2 : (v : ℕ) - 1 ∈ T) →
          σ v = ⟨(v : ℕ) - 1, by have := v.isLt; omega⟩ := by
        intro v hpos h2
        have hnr : v ∉ rem := by
          simp [rem, used, hpos, h2]
        have hn1 : (v : ℕ) ∉ T := by
          intro h1
          have := hT.2 ((v : ℕ) - 1) h2 (v : ℕ) h1 (by omega)
          omega
        simp [σ, hnr, hn1]
      refine ⟨σ, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun v => ?_⟩, ?_⟩, ?_⟩
      · by_cases hv : v ∈ rem
        · rw [hσ_rem v hv]
          have hmem : (e (τ (e.symm ⟨v, hv⟩))).1 ∈ rem := (e _).2
          rw [hσ_rem _ hmem]
          constructor
          · intro h
            have h' : e (τ (e.symm ⟨v, hv⟩)) = ⟨v, hv⟩ := Subtype.ext h
            have h'' := congrArg e.symm h'
            rw [e.symm_apply_apply] at h''
            exact (hDτ (e.symm ⟨v, hv⟩)).1 h''
          · simp only [Subtype.coe_eta, e.symm_apply_apply, (hDτ _).2, e.apply_symm_apply]
        · have hvu : v ∈ used := by
            by_contra hnu; exact hv (mem_sdiff.mpr ⟨mem_univ _, hnu⟩)
          rcases (mem_filter.mp hvu).2 with h1 | ⟨hpos, h2⟩
          · rw [hσ_left v h1]
            constructor
            · intro h; have := congrArg Fin.val h; dsimp at this; omega
            · rw [hσ_right ⟨(v : ℕ) + 1, hT.1 (v : ℕ) h1⟩ (by dsimp; omega) (by simpa using h1)]
              exact Fin.ext (by simp)
          · rw [hσ_right v hpos h2]
            constructor
            · intro h; have := congrArg Fin.val h; dsimp at this; omega
            · rw [hσ_left ⟨(v : ℕ) - 1, by have := v.isLt; omega⟩ h2]
              exact Fin.ext (by dsimp; omega)
      · intro i hi
        have hlt := hT.1 i hi
        refine ⟨by omega, ?_⟩
        rw [hσ_left ⟨i, by omega⟩ hi]
      · funext i
        have h1 : σ (e i).1 = (e (τ i)).1 := by
          rw [hσ_rem (e i).1 (e i).2]
          simp
        have h2 : σ (e i).1 ∈ rem := by rw [h1]; exact (e (τ i)).2
        simp only [h2, ↓reduceDIte]
        apply e.injective
        exact Subtype.ext (by simpa using h1)
  rw [hcard_eq, card_diagrams]

/-- Subsets of `range m` of size `b` with no two adjacent elements. -/
private def nonAdjSubsets (m b : ℕ) : Finset (Finset ℕ) :=
  (range m).powersetCard b |>.filter fun T => ∀ i ∈ T, ∀ j ∈ T, i < j → i + 1 < j

private theorem card_nonAdjSubsets (m b : ℕ) :
    (nonAdjSubsets m b).card = Nat.choose (m + 1 - b) b := by
  induction m using Nat.strong_induction_on generalizing b with
  | _ m ih =>
    match m with
    | 0 =>
      cases b with
      | zero =>
        have h : nonAdjSubsets 0 0 = {∅} := by
          ext T; simp only [nonAdjSubsets, mem_filter, mem_powersetCard, mem_singleton]
          constructor
          · rintro ⟨⟨_, hcard⟩, _⟩; exact Finset.card_eq_zero.mp hcard
          · rintro rfl; simp
        rw [h]; simp
      | succ b =>
        have h : nonAdjSubsets 0 (b + 1) = ∅ := by
          ext T; simp only [nonAdjSubsets, mem_filter, mem_powersetCard, notMem_empty, iff_false]
          rintro ⟨⟨h1, h2⟩, _⟩
          have := Finset.card_le_card h1
          simp only [card_range] at this
          omega
        rw [h]; simp [Nat.choose_eq_zero_of_lt]
    | 1 =>
      cases b with
      | zero =>
        have h : nonAdjSubsets 1 0 = {∅} := by
          ext T; simp only [nonAdjSubsets, mem_filter, mem_powersetCard, mem_singleton]
          constructor
          · rintro ⟨⟨_, hcard⟩, _⟩; exact Finset.card_eq_zero.mp hcard
          · rintro rfl; simp
        rw [h]; simp
      | succ b =>
        cases b with
        | zero =>
          have h : nonAdjSubsets 1 1 = {{0}} := by
            ext T
            simp only [nonAdjSubsets, mem_filter, mem_powersetCard, mem_singleton]
            constructor
            · rintro ⟨⟨hsub, hcard⟩, _⟩
              obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
              have hx : x ∈ range 1 := hsub (mem_singleton_self x)
              simp only [mem_range] at hx
              have : x = 0 := by omega
              rw [this]
            · rintro rfl
              refine ⟨⟨by simp, by simp⟩, by intro i hi j hj hij; simp at hi hj; omega⟩
          rw [h]; simp
        | succ b =>
          have h : nonAdjSubsets 1 (b + 2) = ∅ := by
            ext T; simp only [nonAdjSubsets, mem_filter, mem_powersetCard, notMem_empty, iff_false]
            rintro ⟨⟨hsub, hcard⟩, _⟩
            have := Finset.card_le_card hsub
            simp at this; omega
          rw [h]; simp [Nat.choose_eq_zero_of_lt]
    | m + 2 =>
      cases b with
      | zero =>
        have h : nonAdjSubsets (m + 2) 0 = {∅} := by
          ext T; simp only [nonAdjSubsets, mem_filter, mem_powersetCard, mem_singleton]
          constructor
          · rintro ⟨⟨_, hcard⟩, _⟩; exact Finset.card_eq_zero.mp hcard
          · rintro rfl; simp
        rw [h]; simp
      | succ b =>
        let A := (nonAdjSubsets (m + 2) (b + 1)).filter fun T => m + 1 ∉ T
        let B := (nonAdjSubsets (m + 2) (b + 1)).filter fun T => m + 1 ∈ T
        have hsplit : (nonAdjSubsets (m + 2) (b + 1)).card = A.card + B.card := by
          dsimp only [A, B]
          exact (Finset.card_filter_add_card_filter_not
            (s := nonAdjSubsets (m + 2) (b + 1)) (p := fun T => m + 1 ∈ T)).symm.trans
            (add_comm _ _)
        have hA : A = nonAdjSubsets (m + 1) (b + 1) := by
          ext T
          simp only [A, nonAdjSubsets, mem_filter, mem_powersetCard]
          constructor
          · rintro ⟨⟨⟨hsub, hcard⟩, hna⟩, hnot⟩
            refine ⟨⟨fun x hx => ?_, hcard⟩, hna⟩
            have := mem_range.mp (hsub hx)
            have hne : x ≠ m + 1 := fun h => hnot (h ▸ hx)
            exact mem_range.mpr (by omega)
          · rintro ⟨⟨hsub, hcard⟩, hna⟩
            refine ⟨⟨⟨fun x hx => mem_range.mpr (by have := mem_range.mp (hsub hx); omega),
              hcard⟩, hna⟩, fun h => by have := mem_range.mp (hsub h); omega⟩
        have hB : B.card = (nonAdjSubsets m b).card := by
          apply card_nbij (fun T => T.erase (m + 1))
          · intro T hT
            obtain ⟨hTn, hmem⟩ := mem_filter.mp hT
            obtain ⟨hTp, hna⟩ := mem_filter.mp hTn
            obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hTp
            refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩, ?_⟩
            · obtain ⟨hne, hxT⟩ := mem_erase.mp hx
              have hxlt := mem_range.mp (hsub hxT)
              have hne2 : x ≠ m := by
                intro hxm
                have := hna x hxT (m + 1) hmem (by omega)
                omega
              exact mem_range.mpr (by omega)
            · rw [card_erase_of_mem hmem, hcard]; omega
            · intro i hi j hj hij
              exact hna i (mem_of_mem_erase hi) j (mem_of_mem_erase hj) hij
          · intro T₁ hT₁ T₂ hT₂ heq
            dsimp at heq
            have hm1 := (mem_filter.mp hT₁).2
            have hm2 := (mem_filter.mp hT₂).2
            rw [← insert_erase hm1, ← insert_erase hm2, heq]
          · intro S hS
            obtain ⟨hSp, hna⟩ := mem_filter.mp hS
            obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hSp
            have hnot : m + 1 ∉ S := fun h => by have := mem_range.mp (hsub h); omega
            refine ⟨insert (m + 1) S, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩,
              ?_⟩, mem_insert_self _ _⟩, erase_insert hnot⟩
            · intro x hx
              rcases mem_insert.mp hx with rfl | hxS
              · exact mem_range.mpr (by omega)
              · exact mem_range.mpr (by have := mem_range.mp (hsub hxS); omega)
            · rw [card_insert_of_notMem hnot, hcard]
            · intro i hi j hj hij
              rcases mem_insert.mp hi with rfl | hiS <;> rcases mem_insert.mp hj with rfl | hjS
              · omega
              · have := mem_range.mp (hsub hjS); omega
              · have := mem_range.mp (hsub hiS); omega
              · exact hna i hiS j hjS hij
        rw [hsplit, hA, hB, ih (m + 1) (by omega) (b + 1), ih m (by omega) b]
        by_cases hle : b ≤ m + 1
        · have h1 : m + 2 + 1 - (b + 1) = (m + 1 - b) + 1 := by omega
          have h2 : m + 1 + 1 - (b + 1) = m + 1 - b := by omega
          rw [h1, h2, Nat.choose_succ_succ, add_comm]
        · have h0 : m + 2 + 1 - (b + 1) = 0 := by omega
          have h1 : m + 1 + 1 - (b + 1) = 0 := by omega
          have h2 : m + 1 - b = 0 := by omega
          rw [h0, h1, h2]
          simp [Nat.choose_eq_zero_of_lt (by omega : 0 < b + 1),
            Nat.choose_eq_zero_of_lt (by omega : 0 < b)]

private noncomputable abbrev bit (P : Prop) : ℚ :=
  @ite _ P (Classical.propDecidable P) 1 0

/-- Inclusion-exclusion for a fixed bubble `(a, p)` with `1 ≤ p` and `a + p ≤ 2 * n`. -/
private theorem card_diagrams_isBubble {n a p : ℕ} (hp1 : 1 ≤ p) (hle : a + p ≤ 2 * n)
    (ha1 : a ≠ 1) (hap1 : a + p ≠ 2 * n - 1) :
    (((diagrams n).filter (fun σ => IsBubble σ a p)).card : ℚ) =
      let f : ℕ := (if 2 ≤ a then 1 else 0) + (if a + p ≤ 2 * n - 2 then 1 else 0)
      ∑ b ∈ range (p / 2 + 1), (-1 : ℚ) ^ b * (Nat.choose (p - b) b : ℚ) * D (n - f - b) := by
  classical
  let B : Finset ℕ :=
    (if 2 ≤ a then {a - 2} else ∅) ∪ (if a + p ≤ 2 * n - 2 then {a + p} else ∅)
  have hB_card : B.card = (if 2 ≤ a then 1 else 0) + (if a + p ≤ 2 * n - 2 then 1 else 0) := by
    by_cases h1 : 2 ≤ a <;> by_cases h2 : a + p ≤ 2 * n - 2
    · simp only [B, ite_eq_left h1, ite_eq_left h2, Finset.singleton_union]
      rw [Finset.card_pair]; omega
    · simp [B, h1, h2]
    · simp [B, h1, h2]
    · simp [B, h1, h2]
  have hB_valid : IsValidEdgeSet n B := by
    refine ⟨?_, ?_⟩
    · intro i hi
      simp only [B, mem_union] at hi
      rcases hi with hi | hi
      · split_ifs at hi with h1
        · simp only [mem_singleton] at hi; omega
        · simp at hi
      · split_ifs at hi with h2
        · simp only [mem_singleton] at hi; omega
        · simp at hi
    · intro i hi j hj hij
      simp only [B, mem_union] at hi hj
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · by_cases h1 : 2 ≤ a
        · simp only [ite_eq_left h1, mem_singleton] at hi hj; omega
        · simp only [ite_eq_right h1, notMem_empty] at hi
      · by_cases h1 : 2 ≤ a
        · by_cases h2 : a + p ≤ 2 * n - 2
          · simp only [ite_eq_left h1, ite_eq_left h2, mem_singleton] at hi hj; omega
          · simp only [ite_eq_right h2, notMem_empty] at hj
        · simp only [ite_eq_right h1, notMem_empty] at hi
      · by_cases h1 : 2 ≤ a
        · by_cases h2 : a + p ≤ 2 * n - 2
          · simp only [ite_eq_left h1, ite_eq_left h2, mem_singleton] at hi hj; omega
          · simp only [ite_eq_right h2, notMem_empty] at hi
        · simp only [ite_eq_right h1, notMem_empty] at hj
      · by_cases h2 : a + p ≤ 2 * n - 2
        · simp only [ite_eq_left h2, mem_singleton] at hi hj; omega
        · simp only [ite_eq_right h2, notMem_empty] at hi
  let I : Finset ℕ := Ico a (a + p - 1)
  -- Characterize `IsBubble σ a p` for `σ ∈ diagrams n` via `HasAllEdges B σ` and no edge in `I`.
  have hchar : ∀ σ ∈ diagrams n,
      IsBubble σ a p ↔ (HasAllEdges B σ ∧ ∀ j ∈ I, ¬Edge σ j) := by
    intro σ hσ
    have hD : IsLinearChordDiagram n σ := (mem_filter.mp hσ).2
    constructor
    · intro hb
      obtain ⟨_, _, hmid, hleft, hright⟩ := hb
      have hno : ∀ j ∈ Ico a (a + p), ¬Edge σ j := by
        intro j hj
        have hj1 := (mem_Ico.mp hj).1
        have hj2 := (mem_Ico.mp hj).2
        have hns := hmid ⟨j, by omega⟩ hj1 hj2
        rw [isShortChordVertex_iff hD] at hns
        exact fun he => hns (Or.inr he)
      have hno_am1 : 0 < a → ¬Edge σ (a - 1) := by
        intro hpos he
        have hns := hmid ⟨a, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        rw [isShortChordVertex_iff hD] at hns
        exact hns (Or.inl ⟨hpos, he⟩)
      refine ⟨?_, fun j hj => hno j (mem_Ico.mpr ⟨(mem_Ico.mp hj).1, by
        have := (mem_Ico.mp hj).2; omega⟩)⟩
      intro i hi
      simp only [B, mem_union] at hi
      rcases hi with hi | hi
      · by_cases h1 : 2 ≤ a
        · simp only [ite_eq_left h1, mem_singleton] at hi; subst hi
          have hsc := hleft ⟨a - 1, by omega⟩ (by dsimp; omega)
          rw [isShortChordVertex_iff hD] at hsc
          rcases hsc with ⟨_, he⟩ | he
          · simpa [show a - 1 - 1 = a - 2 by omega] using he
          · exact False.elim (hno_am1 (by omega) he)
        · simp only [ite_eq_right h1, notMem_empty] at hi
      · by_cases h2 : a + p ≤ 2 * n - 2
        · simp only [ite_eq_left h2, mem_singleton] at hi; subst hi
          have hsc := hright ⟨a + p, by omega⟩ rfl
          rw [isShortChordVertex_iff hD] at hsc
          rcases hsc with ⟨_, he⟩ | he
          · exact False.elim (hno (a + p - 1) (mem_Ico.mpr ⟨by omega, by omega⟩) he)
          · exact he
        · simp only [ite_eq_right h2, notMem_empty] at hi
    · rintro ⟨hBσ, hnoI⟩
      have hno_am1 : 0 < a → ¬Edge σ (a - 1) := by
        intro hpos
        have ha2 : 2 ≤ a := by omega
        have he : Edge σ (a - 2) := hBσ (a - 2) (by simp [B, ha2])
        have h := edges_disjoint hD (by omega : (a - 2) + 1 < 2 * n) he
        simpa [show a - 2 + 1 = a - 1 by omega] using h
      have hno_last : ¬Edge σ (a + p - 1) := by
        by_cases h2 : a + p ≤ 2 * n - 2
        · have he : Edge σ (a + p) := hBσ (a + p) (by simp [B, h2])
          intro hbad
          have h := edges_disjoint hD (by omega : (a + p - 1) + 1 < 2 * n) hbad
          exact h (by simpa [show a + p - 1 + 1 = a + p by omega] using he)
        · exact no_last_edge σ (by omega)
      refine ⟨hp1, hle, ?_, ?_, ?_⟩
      · intro i hi1 hi2
        rw [isShortChordVertex_iff hD]
        rintro (⟨hpos, he⟩ | he)
        · by_cases hia : (i : ℕ) = a
          · exact hno_am1 (by omega) (hia ▸ he)
          · exact hnoI ((i : ℕ) - 1) (mem_Ico.mpr ⟨by omega, by omega⟩) he
        · by_cases hil : (i : ℕ) = a + p - 1
          · exact hno_last (hil ▸ he)
          · exact hnoI (i : ℕ) (mem_Ico.mpr ⟨hi1, by omega⟩) he
      · intro i hi
        have ha2 : 2 ≤ a := by omega
        have he : Edge σ (a - 2) := hBσ (a - 2) (by simp [B, ha2])
        rw [isShortChordVertex_iff hD]
        left
        exact ⟨by omega, by simpa [show (i : ℕ) - 1 = a - 2 by omega] using he⟩
      · intro i hi
        have h2 : a + p ≤ 2 * n - 2 := by omega
        have he : Edge σ (a + p) := hBσ (a + p) (by simp [B, h2])
        rw [isShortChordVertex_iff hD]
        right
        exact hi.symm ▸ he
  -- Inclusion-exclusion over `T ⊆ I`.
  have hie : (((diagrams n).filter (fun σ => IsBubble σ a p)).card : ℚ) =
      ∑ T ∈ I.powerset, (-1 : ℚ) ^ T.card *
        (((diagrams n).filter (HasAllEdges (B ∪ T))).card : ℚ) := by
    have h1 : (((diagrams n).filter (fun σ => IsBubble σ a p)).card : ℚ) =
        ∑ σ ∈ diagrams n, bit (HasAllEdges B σ) * ∏ j ∈ I, (1 - bit (Edge σ j)) := by
      rw [Finset.natCast_card_filter]
      apply sum_congr rfl
      intro σ hσ
      by_cases hb : IsBubble σ a p
      · have hch := (hchar σ hσ).mp hb
        have hprod : ∏ j ∈ I, (1 - bit (Edge σ j)) = 1 :=
          prod_eq_one fun j hj => by simp [bit, hch.2 j hj]
        simp [hb, bit, hch.1, hprod]
      · simp only [hb, ↓reduceIte]
        have hch : ¬(HasAllEdges B σ ∧ ∀ j ∈ I, ¬Edge σ j) := fun h => hb ((hchar σ hσ).mpr h)
        by_cases hBσ : HasAllEdges B σ
        · have hall : ∃ j ∈ I, Edge σ j := by
            by_contra hno; push Not at hno; exact hch ⟨hBσ, hno⟩
          obtain ⟨j, hj, hej⟩ := hall
          have hprod : ∏ k ∈ I, (1 - bit (Edge σ k)) = 0 :=
            prod_eq_zero hj (by simp [bit, hej])
          simp [hprod]
        · simp [bit, hBσ]
    rw [h1]
    have h2 : ∀ σ : DiagramMap n,
        bit (HasAllEdges B σ) * ∏ j ∈ I, (1 - bit (Edge σ j)) =
          ∑ T ∈ I.powerset, (-1 : ℚ) ^ T.card * bit (HasAllEdges (B ∪ T) σ) := by
      intro σ
      have hprod : ∏ j ∈ I, (1 - bit (Edge σ j)) =
          ∑ T ∈ I.powerset, (-1 : ℚ) ^ T.card * ∏ j ∈ T, bit (Edge σ j) := by
        have := Finset.prod_one_add (s := I) (f := fun j => -bit (Edge σ j))
        simpa [sub_eq_add_neg, prod_neg] using this
      rw [hprod, mul_sum]
      apply sum_congr rfl
      intro T _
      have hbitT : ∏ j ∈ T, bit (Edge σ j) = bit (HasAllEdges T σ) := by
        by_cases hTσ : HasAllEdges T σ
        · rw [prod_eq_one fun j hj => by simp [bit, hTσ j hj]]
          simp [bit, hTσ]
        · have hTσ' : ∃ j ∈ T, ¬Edge σ j := by simpa [HasAllEdges] using hTσ
          obtain ⟨j, hj, hnj⟩ := hTσ'
          rw [prod_eq_zero hj (by simp [bit, hnj])]
          simp [bit, hTσ]
      rw [hbitT]
      have hmul : bit (HasAllEdges B σ) * bit (HasAllEdges T σ) = bit (HasAllEdges (B ∪ T) σ) := by
        have hiff : HasAllEdges (B ∪ T) σ ↔ HasAllEdges B σ ∧ HasAllEdges T σ := by
          simp [HasAllEdges, or_imp, forall_and]
        by_cases h1 : HasAllEdges B σ <;> by_cases h2 : HasAllEdges T σ <;>
          simp [bit, hiff, h1, h2]
      rw [← mul_assoc, mul_comm (bit (HasAllEdges B σ)), mul_assoc, hmul]
    simp_rw [h2]
    rw [sum_comm]
    apply sum_congr rfl
    intro T _
    rw [← mul_sum]
    congr 1
    rw [Finset.natCast_card_filter]
    apply sum_congr rfl
    intro σ _
    by_cases h : HasAllEdges (B ∪ T) σ <;> simp [bit, h]
  rw [hie]
  -- Drop subsets `T ⊆ I` that contain two adjacent elements.
  let good := I.powerset.filter fun T => ∀ i ∈ T, ∀ j ∈ T, i < j → i + 1 < j
  have hdrop : ∑ T ∈ I.powerset, (-1 : ℚ) ^ T.card *
        (((diagrams n).filter (HasAllEdges (B ∪ T))).card : ℚ) =
      ∑ T ∈ good, (-1 : ℚ) ^ T.card *
        (((diagrams n).filter (HasAllEdges (B ∪ T))).card : ℚ) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro T hT
    split_ifs with hna
    · rfl
    · push Not at hna
      obtain ⟨i, hi, j, hj, hij, hle1⟩ := hna
      have hji : j = i + 1 := by omega
      have hempty : (diagrams n).filter (HasAllEdges (B ∪ T)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro σ hσ hhas
        have hD := (mem_filter.mp hσ).2
        have hIsub := mem_powerset.mp hT
        have hilt : i + 1 < 2 * n := by
          have := (mem_Ico.mp (hIsub hi)).2; omega
        exact edges_disjoint hD hilt (hhas i (mem_union_right B hi))
          (hji ▸ hhas j (mem_union_right B hj))
      simp [hempty]
  rw [hdrop]
  -- Evaluate the diagram count on each `T ∈ good`.
  have heval : ∀ T ∈ good,
      (((diagrams n).filter (HasAllEdges (B ∪ T))).card : ℚ) = D (n - B.card - T.card) := by
    intro T hT
    obtain ⟨hTp, hna⟩ := mem_filter.mp hT
    have hTsub := mem_powerset.mp hTp
    have hdisj : Disjoint B T := by
      rw [Finset.disjoint_left]
      intro x hxB hxT
      have hxI := mem_Ico.mp (hTsub hxT)
      simp only [B, mem_union] at hxB
      rcases hxB with hxB | hxB
      · by_cases h1 : 2 ≤ a
        · simp only [ite_eq_left h1, mem_singleton] at hxB; omega
        · simp only [ite_eq_right h1, notMem_empty] at hxB
      · by_cases h2 : a + p ≤ 2 * n - 2
        · simp only [ite_eq_left h2, mem_singleton] at hxB; omega
        · simp only [ite_eq_right h2, notMem_empty] at hxB
    have hBT_valid : IsValidEdgeSet n (B ∪ T) := by
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases mem_union.mp hx with hxB | hxT
        · exact hB_valid.1 x hxB
        · have := (mem_Ico.mp (hTsub hxT)).2; omega
      · intro x hx y hy hxy
        rcases mem_union.mp hx with hxB | hxT <;> rcases mem_union.mp hy with hyB | hyT
        · exact hB_valid.2 x hxB y hyB hxy
        · have hyI := mem_Ico.mp (hTsub hyT)
          simp only [B, mem_union] at hxB
          rcases hxB with hxB | hxB
          · by_cases h1 : 2 ≤ a
            · simp only [ite_eq_left h1, mem_singleton] at hxB; omega
            · simp only [ite_eq_right h1, notMem_empty] at hxB
          · by_cases h2 : a + p ≤ 2 * n - 2
            · simp only [ite_eq_left h2, mem_singleton] at hxB; omega
            · simp only [ite_eq_right h2, notMem_empty] at hxB
        · have hxI := mem_Ico.mp (hTsub hxT)
          simp only [B, mem_union] at hyB
          rcases hyB with hyB | hyB
          · by_cases h1 : 2 ≤ a
            · simp only [ite_eq_left h1, mem_singleton] at hyB; omega
            · simp only [ite_eq_right h1, notMem_empty] at hyB
          · by_cases h2 : a + p ≤ 2 * n - 2
            · simp only [ite_eq_left h2, mem_singleton] at hyB; omega
            · simp only [ite_eq_right h2, notMem_empty] at hyB
        · exact hna x hxT y hyT hxy
    have hcard := (card_diagrams_hasAllEdges hBT_valid).2
    rw [card_union_of_disjoint hdisj, Nat.sub_add_eq] at hcard
    exact hcard
  rw [sum_congr rfl fun T hT => by rw [heval T hT]]
  -- Group `T ∈ good` by `b = T.card`.
  have hcard_le : ∀ T ∈ good, T.card < p / 2 + 1 := by
    intro T hT
    obtain ⟨hTp, hna⟩ := mem_filter.mp hT
    have hTsub := mem_powerset.mp hTp
    -- Shift `T` down by `a` to lie in `nonAdjSubsets (p - 1) T.card`.
    let S := T.image (fun x => x - a)
    have hS : S ∈ nonAdjSubsets (p - 1) T.card := by
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        have := mem_Ico.mp (hTsub hx)
        exact mem_range.mpr (by omega)
      · rw [card_image_of_injOn]
        intro x₁ hx₁ x₂ hx₂ h
        dsimp at h
        have h1 := (mem_Ico.mp (hTsub hx₁)).1
        have h2 := (mem_Ico.mp (hTsub hx₂)).1
        omega
      · intro i hi j hj hij
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
        have h1 := (mem_Ico.mp (hTsub hx)).1
        have h2 := (mem_Ico.mp (hTsub hy)).1
        have := hna x hx y hy (by omega)
        omega
    have hpos : 0 < (nonAdjSubsets (p - 1) T.card).card := card_pos.mpr ⟨S, hS⟩
    rw [card_nonAdjSubsets] at hpos
    have hne : Nat.choose (p - 1 + 1 - T.card) T.card ≠ 0 := by omega
    have hle' : T.card ≤ p - 1 + 1 - T.card := by
      by_contra hlt
      exact hne (Nat.choose_eq_zero_of_lt (by omega))
    omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (p / 2 + 1))
    (fun T hT => mem_range.mpr (hcard_le T hT))]
  apply sum_congr rfl
  intro b _
  have hfiber : (good.filter fun T => T.card = b).card = (nonAdjSubsets (p - 1) b).card := by
    apply card_nbij (fun T => T.image (fun x => x - a))
    · intro T hT
      obtain ⟨hTg, hcard⟩ := mem_filter.mp hT
      obtain ⟨hTp, hna⟩ := mem_filter.mp hTg
      have hTsub := mem_powerset.mp hTp
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        have := mem_Ico.mp (hTsub hx)
        exact mem_range.mpr (by omega)
      · rw [card_image_of_injOn, hcard]
        intro x₁ hx₁ x₂ hx₂ h
        dsimp at h
        have h1 := (mem_Ico.mp (hTsub hx₁)).1
        have h2 := (mem_Ico.mp (hTsub hx₂)).1
        omega
      · intro i hi j hj hij
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
        have h1 := (mem_Ico.mp (hTsub hx)).1
        have h2 := (mem_Ico.mp (hTsub hy)).1
        have := hna x hx y hy (by omega)
        omega
    · intro T₁ hT₁ T₂ hT₂ heq
      dsimp at heq
      have h1sub := mem_powerset.mp (mem_filter.mp (mem_filter.mp hT₁).1).1
      have h2sub := mem_powerset.mp (mem_filter.mp (mem_filter.mp hT₂).1).1
      ext x
      constructor
      · intro hx
        have hxa := (mem_Ico.mp (h1sub hx)).1
        have hm : x - a ∈ T₂.image (fun y => y - a) := heq ▸ mem_image_of_mem _ hx
        obtain ⟨y, hy, hyx⟩ := mem_image.mp hm
        have hya := (mem_Ico.mp (h2sub hy)).1
        have : y = x := by omega
        exact this ▸ hy
      · intro hx
        have hxa := (mem_Ico.mp (h2sub hx)).1
        have hm : x - a ∈ T₁.image (fun y => y - a) := heq.symm ▸ mem_image_of_mem _ hx
        obtain ⟨y, hy, hyx⟩ := mem_image.mp hm
        have hya := (mem_Ico.mp (h1sub hy)).1
        have : y = x := by omega
        exact this ▸ hy
    · intro S hS
      obtain ⟨hSp, hna⟩ := mem_filter.mp hS
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hSp
      refine ⟨S.image (· + a), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩, ?_⟩, ?_⟩
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        have := mem_range.mp (hsub hy)
        exact mem_Ico.mpr ⟨by omega, by omega⟩
      · intro i hi j hj hij
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
        have := hna x hx y hy (by omega)
        omega
      · rw [card_image_of_injOn (fun _ _ _ _ h => by omega), hcard]
      · ext y
        simp only [mem_image]
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
        · intro hy; exact ⟨y + a, ⟨y, hy, rfl⟩, by omega⟩
  rw [sum_congr rfl fun T hT => by rw [(mem_filter.mp hT).2, hB_card]]
  rw [sum_const, nsmul_eq_mul, hfiber, card_nonAdjSubsets, show p - 1 + 1 = p by omega]
  ring

private theorem bubbleCount_eq_zero_of_zero (n : ℕ) : bubbleCount n 0 = 0 := by
  unfold bubbleCount
  apply sum_eq_zero
  intro σ _
  simp [IsBubble]

private theorem bubbleCount_eq_zero_of_gt {n p : ℕ} (hp : 2 * n < p) : bubbleCount n p = 0 := by
  unfold bubbleCount
  apply sum_eq_zero
  intro σ _
  have h : (range (2 * n)).filter (fun a => IsBubble σ a p) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro a _ hb
    have := hb.2.1; omega
  simp [h]

/-- Exact inclusion-exclusion formula for `bubbleCount n p` (`1 ≤ p ≤ 2 * n`). -/
private theorem bubbleCount_eq_sum (n p : ℕ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2 * n) :
    (bubbleCount n p : ℚ) =
      ∑ b ∈ range (p / 2 + 1), (-1 : ℚ) ^ b * (Nat.choose (p - b) b : ℚ) *
        ((if p = 2 * n then D (n - b) else 0) +
         (if p ≤ 2 * n - 2 then 2 * D (n - 1 - b) else 0) +
         (if p ≤ 2 * n - 4 then ((2 * n - 3 - p : ℕ) : ℚ) * D (n - 2 - b) else 0)) := by
  classical
  have hswap : (bubbleCount n p : ℚ) =
      ∑ a ∈ range (2 * n), (((diagrams n).filter (fun σ => IsBubble σ a p)).card : ℚ) := by
    unfold bubbleCount diagrams
    push_cast
    simp_rw [Finset.natCast_card_filter]
    rw [sum_comm]
  rw [hswap]
  -- Split `a ∈ range (2 * n)` into valid positions vs invalid positions (which contribute 0).
  have hinvalid : ∀ a ∈ range (2 * n),
      (¬(a + p ≤ 2 * n) ∨ a = 1 ∨ a + p = 2 * n - 1) →
      (((diagrams n).filter (fun σ => IsBubble σ a p)).card : ℚ) = 0 := by
    intro a _ hbad
    have hempty : (diagrams n).filter (fun σ => IsBubble σ a p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ hσ hb
      have hD := (mem_filter.mp hσ).2
      obtain ⟨_, hle, hmid, hleft, hright⟩ := hb
      rcases hbad with h1 | rfl | h3
      · exact h1 hle
      · have h0 := hleft ⟨0, by omega⟩ rfl
        rw [isShortChordVertex_iff hD] at h0
        rcases h0 with ⟨hpos, _⟩ | he0
        · dsimp at hpos; omega
        · have h1' := hmid ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          rw [isShortChordVertex_iff hD] at h1'
          exact h1' (Or.inl ⟨Nat.one_pos, he0⟩)
      · have hlast := hright ⟨2 * n - 1, by omega⟩ (by dsimp; omega)
        rw [isShortChordVertex_iff hD] at hlast
        rcases hlast with ⟨_, he⟩ | he
        · have hprev := hmid ⟨2 * n - 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          rw [isShortChordVertex_iff hD] at hprev
          exact hprev (Or.inr (by simpa [show 2 * n - 1 - 1 = 2 * n - 2 by omega] using he))
        · exact no_last_edge σ (by dsimp; omega) he
    simp [hempty]
  -- Rewrite the sum over `a` as a sum over `b` by summing the multiplicity of each `f ∈ {0, 1, 2}`.
  have hterm : ∀ a ∈ range (2 * n),
      (((diagrams n).filter (fun σ => IsBubble σ a p)).card : ℚ) =
        ∑ b ∈ range (p / 2 + 1), (-1 : ℚ) ^ b * (Nat.choose (p - b) b : ℚ) *
          (if a + p ≤ 2 * n ∧ a ≠ 1 ∧ a + p ≠ 2 * n - 1 then
            D (n - ((if 2 ≤ a then 1 else 0) + (if a + p ≤ 2 * n - 2 then 1 else 0)) - b)
          else 0) := by
    intro a ha
    by_cases hok : a + p ≤ 2 * n ∧ a ≠ 1 ∧ a + p ≠ 2 * n - 1
    · rw [card_diagrams_isBubble hp1 hok.1 hok.2.1 hok.2.2]
      apply sum_congr rfl; intro b _; simp [hok]
    · have hbad : ¬(a + p ≤ 2 * n) ∨ a = 1 ∨ a + p = 2 * n - 1 := by tauto
      rw [hinvalid a ha hbad]
      symm; apply sum_eq_zero; intro b _; simp [hok]
  rw [sum_congr rfl hterm, sum_comm]
  apply sum_congr rfl
  intro b _
  rw [← mul_sum]
  congr 1
  -- Count how many `a ∈ range (2 * n)` fall into `f = 0`, `f = 1`, `f = 2`.
  have hsplit : ∀ a ∈ range (2 * n),
      (if a + p ≤ 2 * n ∧ a ≠ 1 ∧ a + p ≠ 2 * n - 1 then
        D (n - ((if 2 ≤ a then 1 else 0) + (if a + p ≤ 2 * n - 2 then 1 else 0)) - b)
      else 0) =
      (if a = 0 ∧ p = 2 * n then D (n - b) else 0) +
      (if (a = 0 ∧ p ≤ 2 * n - 2) ∨ (2 ≤ a ∧ a + p = 2 * n) then D (n - 1 - b) else 0) +
      (if 2 ≤ a ∧ a + p ≤ 2 * n - 2 then D (n - 2 - b) else 0) := by
    intro a _
    by_cases ha0 : a = 0
    · subst ha0
      by_cases hp2n : p = 2 * n
      · subst hp2n
        simp [show ¬(2 * n ≤ 2 * n - 2) by omega, show 2 * n ≠ 2 * n - 1 by omega]
      · by_cases hple : p ≤ 2 * n - 2
        · simp [hp2n, hple, show p ≠ 2 * n - 1 by omega, show p ≤ 2 * n by omega]
        · have h1 : ¬(p ≤ 2 * n - 2) := by omega
          have h2 : ¬(p = 2 * n) := by omega
          have h3 : ¬(0 + p ≤ 2 * n ∧ (0 : ℕ) ≠ 1 ∧ 0 + p ≠ 2 * n - 1) := by omega
          have h4 : ¬((0 : ℕ) = 0 ∧ p = 2 * n) := by omega
          have h5 : ¬(((0 : ℕ) = 0 ∧ p ≤ 2 * n - 2) ∨ (2 ≤ 0 ∧ 0 + p = 2 * n)) := by omega
          have h6 : ¬(2 ≤ 0 ∧ 0 + p ≤ 2 * n - 2) := by omega
          rw [ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, add_zero,
            add_zero]
    · by_cases ha1 : a = 1
      · subst ha1; simp
      · have ha2 : 2 ≤ a := by omega
        by_cases hle2 : a + p ≤ 2 * n - 2
        · have hle0 : a + p ≤ 2 * n := by omega
          have hne1 : a + p ≠ 2 * n - 1 := by omega
          have hne2 : a + p ≠ 2 * n := by omega
          simp [ha0, ha1, ha2, hle2, hle0, hne1, hne2]
        · by_cases heq : a + p = 2 * n
          · have hne1 : a + p ≠ 2 * n - 1 := by omega
            have hle0 : a + p ≤ 2 * n := by omega
            have hok : a + p ≤ 2 * n ∧ a ≠ 1 ∧ a + p ≠ 2 * n - 1 := ⟨hle0, ha1, hne1⟩
            rw [ite_eq_left hok, ite_eq_left ha2, ite_eq_right hle2, add_zero,
              ite_eq_right (fun h => ha0 h.1),
              ite_eq_left (Or.inr ⟨ha2, heq⟩),
              ite_eq_right (fun h => hle2 h.2), zero_add, add_zero]
          · have hnot : ¬(a + p ≤ 2 * n ∧ a ≠ 1 ∧ a + p ≠ 2 * n - 1) := by omega
            simp [ha0, ha2, hle2, heq, hnot]
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib]
  congr 1
  · congr 1
    · -- f = 0: `a = 0 ∧ p = 2 * n`
      by_cases hp2n : p = 2 * n
      · rw [ite_eq_left hp2n, sum_eq_single 0]
        · simp [hp2n]
        · intro a _ ha0; simp [ha0]
        · intro h0; simp only [mem_range] at h0; omega
      · rw [ite_eq_right hp2n]
        apply sum_eq_zero; intro a _; simp [hp2n]
    · -- f = 1: `(a = 0 ∧ p ≤ 2 * n - 2) ∨ (2 ≤ a ∧ a + p = 2 * n)`
      by_cases hple : p ≤ 2 * n - 2
      · rw [ite_eq_left hple]
        let s1 := (range (2 * n)).filter fun a =>
          (a = 0 ∧ p ≤ 2 * n - 2) ∨ (2 ≤ a ∧ a + p = 2 * n)
        have hs1 : s1 = {0, 2 * n - p} := by
          ext a; simp only [s1, mem_filter, mem_range, mem_insert, mem_singleton]; omega
        rw [← sum_filter]
        change ∑ _a ∈ s1, D (n - 1 - b) = 2 * D (n - 1 - b)
        rw [hs1, sum_pair (by omega : 0 ≠ 2 * n - p)]
        ring
      · rw [ite_eq_right hple]
        apply sum_eq_zero; intro a _
        have : ¬((a = 0 ∧ p ≤ 2 * n - 2) ∨ (2 ≤ a ∧ a + p = 2 * n)) := by omega
        simp [this]
  · -- f = 2: `2 ≤ a ∧ a + p ≤ 2 * n - 2`
    by_cases hple : p ≤ 2 * n - 4
    · rw [ite_eq_left hple]
      let s2 := (range (2 * n)).filter fun a => 2 ≤ a ∧ a + p ≤ 2 * n - 2
      have hs2 : s2 = Icc 2 (2 * n - 2 - p) := by
        ext a; simp only [s2, mem_filter, mem_range, mem_Icc]; omega
      rw [← sum_filter]
      change ∑ _a ∈ s2, D (n - 2 - b) = ((2 * n - 3 - p : ℕ) : ℚ) * D (n - 2 - b)
      rw [hs2, sum_const, nsmul_eq_mul, Nat.card_Icc]
      congr 1
      have : 2 * n - 2 - p + 1 - 2 = 2 * n - 3 - p := by omega
      rw [this]
    · rw [ite_eq_right hple]
      apply sum_eq_zero; intro a _
      have : ¬(2 ≤ a ∧ a + p ≤ 2 * n - 2) := by omega
      simp [this]

/-! ### Part 2: Power series helpers and Theorem 1 -/

private abbrev Q3 := MvPowerSeries (Fin 3) ℚ

private noncomputable def idx (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

private theorem idx_apply_zero (a b c : ℕ) : idx a b c 0 = a := by
  simp [idx]

private theorem idx_apply_one (a b c : ℕ) : idx a b c 1 = b := by
  simp [idx]

private theorem idx_apply_two (a b c : ℕ) : idx a b c 2 = c := by
  simp [idx]

private theorem idx_add (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    idx a₁ b₁ c₁ + idx a₂ b₂ c₂ = idx (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by
  ext i
  fin_cases i <;> simp [idx]

private theorem finsupp_eq_idx (e : Fin 3 →₀ ℕ) : e = idx (e 0) (e 1) (e 2) := by
  ext i
  fin_cases i <;> simp [idx]

private theorem idx_eq_zero_iff (a b c : ℕ) : idx a b c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [idx_apply_zero] using congrArg (fun f : Fin 3 →₀ ℕ => f 0) h
    · simpa [idx_apply_one] using congrArg (fun f : Fin 3 →₀ ℕ => f 1) h
    · simpa [idx_apply_two] using congrArg (fun f : Fin 3 →₀ ℕ => f 2) h
  · rintro ⟨rfl, rfl, rfl⟩; simp [idx]

private theorem isUnit_of_constantCoeff_eq_one (f : Q3)
    (hf : MvPowerSeries.constantCoeff f = 1) : IsUnit f := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, hf]
  exact isUnit_one

private theorem inv_mul_cancel_of_constantCoeff_one (f : Q3)
    (hf : MvPowerSeries.constantCoeff f = 1) : f⁻¹ * f = 1 :=
  MvPowerSeries.inv_mul_cancel f (by rw [hf]; exact one_ne_zero)

private theorem mul_inv_cancel_of_constantCoeff_one (f : Q3)
    (hf : MvPowerSeries.constantCoeff f = 1) : f * f⁻¹ = 1 := by
  rw [mul_comm]; exact inv_mul_cancel_of_constantCoeff_one f hf

private theorem inv_one_sub_eq_subst (u : Q3) (hu : MvPowerSeries.constantCoeff u = 0) :
    (1 - u)⁻¹ = PowerSeries.subst u (PowerSeries.mk fun _ => (1 : ℚ)) := by
  have hsub : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero hu
  have hc : MvPowerSeries.constantCoeff (1 - u) = 1 := by simp [hu]
  have hsubst1 : PowerSeries.subst u (1 : PowerSeries ℚ) = (1 : Q3) := by
    rw [← PowerSeries.coe_substAlgHom hsub, map_one]
  have hmul : (1 - u) * PowerSeries.subst u (PowerSeries.mk fun _ => (1 : ℚ)) = 1 := by
    have h1 : (1 - u) = PowerSeries.subst u (1 - (PowerSeries.X : PowerSeries ℚ)) := by
      rw [PowerSeries.subst_sub hsub, hsubst1, PowerSeries.subst_X hsub]
    rw [h1, ← PowerSeries.subst_mul hsub]
    have hgeom : (1 - (PowerSeries.X : PowerSeries ℚ)) * (PowerSeries.mk fun _ => (1 : ℚ)) = 1 := by
      ext n
      cases n with
      | zero => simp [sub_mul]
      | succ n => simp [sub_mul]
    rw [hgeom, hsubst1]
  calc (1 - u)⁻¹ = (1 - u)⁻¹ * 1 := (mul_one _).symm
    _ = (1 - u)⁻¹ * ((1 - u) * PowerSeries.subst u (PowerSeries.mk fun _ => (1 : ℚ))) := by
        rw [hmul]
    _ = ((1 - u)⁻¹ * (1 - u)) * PowerSeries.subst u (PowerSeries.mk fun _ => (1 : ℚ)) := by
        ring
    _ = PowerSeries.subst u (PowerSeries.mk fun _ => (1 : ℚ)) := by
        rw [inv_mul_cancel_of_constantCoeff_one (1 - u) hc, one_mul]

private theorem inv_one_sub_sq_eq_subst (u : Q3) (hu : MvPowerSeries.constantCoeff u = 0) :
    ((1 - u) ^ 2)⁻¹ = PowerSeries.subst u (PowerSeries.mk fun k => ((k + 1 : ℕ) : ℚ)) := by
  have hsub : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero hu
  have hc : MvPowerSeries.constantCoeff ((1 - u) ^ 2) = 1 := by simp [hu]
  have hsubst1 : PowerSeries.subst u (1 : PowerSeries ℚ) = (1 : Q3) := by
    rw [← PowerSeries.coe_substAlgHom hsub, map_one]
  have hmul : (1 - u) ^ 2 *
      PowerSeries.subst u (PowerSeries.mk fun k => ((k + 1 : ℕ) : ℚ)) = 1 := by
    have h1 : (1 - u) ^ 2 = PowerSeries.subst u ((1 - (PowerSeries.X : PowerSeries ℚ)) ^ 2) := by
      rw [sq, sq, PowerSeries.subst_mul hsub, PowerSeries.subst_sub hsub,
        hsubst1, PowerSeries.subst_X hsub]
    rw [h1, ← PowerSeries.subst_mul hsub]
    have hgeom : (1 - (PowerSeries.X : PowerSeries ℚ)) ^ 2 *
        (PowerSeries.mk fun k => ((k + 1 : ℕ) : ℚ)) = 1 := by
      have hsq : (1 - PowerSeries.X : PowerSeries ℚ) ^ 2 =
          1 - (2 : ℚ) • PowerSeries.X + PowerSeries.X ^ 2 := by
        rw [show (2 : ℚ) • (PowerSeries.X : PowerSeries ℚ) = (2 : PowerSeries ℚ) * PowerSeries.X by
          simp [Algebra.smul_def, map_ofNat]]
        ring
      rw [hsq]
      ext n
      rcases n with _ | _ | n
      · simp [add_mul, sub_mul]
      · simp only [add_mul, sub_mul, one_mul, map_add, map_sub, smul_mul_assoc, map_smul,
          smul_eq_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one,
          Nat.succ_ne_zero, ↓reduceIte]
        have hX2 : PowerSeries.coeff 1
            (PowerSeries.X ^ 2 * PowerSeries.mk fun k => ((k + 1 : ℕ) : ℚ)) = 0 := by
          rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
        rw [hX2]; norm_num
      · simp only [add_mul, sub_mul, one_mul, map_add, map_sub, smul_mul_assoc, map_smul,
          smul_eq_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one,
          Nat.succ_ne_zero, ↓reduceIte]
        have hX2 : PowerSeries.coeff (n + 2)
            (PowerSeries.X ^ 2 * PowerSeries.mk fun k => ((k + 1 : ℕ) : ℚ)) =
            ((n + 1 : ℕ) : ℚ) := by
          rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
            PowerSeries.coeff_mk]
        rw [hX2]
        push_cast
        ring
    rw [hgeom, hsubst1]
  calc ((1 - u) ^ 2)⁻¹ = ((1 - u) ^ 2)⁻¹ * 1 := (mul_one _).symm
    _ = ((1 - u) ^ 2)⁻¹ * ((1 - u) ^ 2 *
          PowerSeries.subst u (PowerSeries.mk fun k => ((k + 1 : ℕ) : ℚ))) := by rw [hmul]
    _ = (((1 - u) ^ 2)⁻¹ * (1 - u) ^ 2) *
          PowerSeries.subst u (PowerSeries.mk fun k => ((k + 1 : ℕ) : ℚ)) := by ring
    _ = PowerSeries.subst u (PowerSeries.mk fun k => ((k + 1 : ℕ) : ℚ)) := by
        rw [inv_mul_cancel_of_constantCoeff_one ((1 - u) ^ 2) hc, one_mul]

private theorem coeff_X_pow_mul (a b c : ℕ) (e : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff e
      ((MvPowerSeries.X 0 : Q3) ^ a * (MvPowerSeries.X 1 : Q3) ^ b *
        (MvPowerSeries.X 2 : Q3) ^ c) =
      if e = idx a b c then 1 else 0 := by
  have h : (MvPowerSeries.X 0 : Q3) ^ a * (MvPowerSeries.X 1 : Q3) ^ b *
      (MvPowerSeries.X 2 : Q3) ^ c = MvPowerSeries.monomial (idx a b c) (1 : ℚ) := by
    simp only [MvPowerSeries.X, MvPowerSeries.monomial_pow, one_pow,
      MvPowerSeries.monomial_mul_monomial, mul_one]
    have hidx : a • Finsupp.single (0 : Fin 3) 1 + b • Finsupp.single 1 1 +
        c • Finsupp.single 2 1 = idx a b c := by
      ext i; fin_cases i <;> simp [idx]
    rw [hidx]
  rw [h, MvPowerSeries.coeff_monomial]

/-- Simplify the first factor of `G` in Theorem 1. -/
private theorem G_factor_eq :
    let s : Q3 := MvPowerSeries.X 0
    let y : Q3 := MvPowerSeries.X 2
    ((1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹) ^ 2)⁻¹ =
      1 + 2 * y ^ 2 * (1 - s * y)⁻¹ + y ^ 4 * ((1 - s * y) ^ 2)⁻¹ := by
  intro s y
  have h1c : MvPowerSeries.constantCoeff (1 - s * y + y ^ 2) = 1 := by simp [s, y]
  have h2c : MvPowerSeries.constantCoeff (1 - s * y) = 1 := by simp [s, y]
  have h3c : MvPowerSeries.constantCoeff (1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹) = 1 := by
    simp [s, y]
  have h1 : (1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹) * (1 - s * y + y ^ 2) = 1 - s * y := by
    calc (1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹) * (1 - s * y + y ^ 2)
        = (1 - s * y + y ^ 2) - y ^ 2 * ((1 - s * y + y ^ 2)⁻¹ * (1 - s * y + y ^ 2)) := by ring
      _ = (1 - s * y + y ^ 2) - y ^ 2 * 1 := by
          rw [inv_mul_cancel_of_constantCoeff_one _ h1c]
      _ = 1 - s * y := by ring
  have hinv : (1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹)⁻¹ = 1 + y ^ 2 * (1 - s * y)⁻¹ := by
    have hmul : (1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹) * (1 + y ^ 2 * (1 - s * y)⁻¹) = 1 := by
      have hsub : 1 + y ^ 2 * (1 - s * y)⁻¹ = (1 - s * y + y ^ 2) * (1 - s * y)⁻¹ := by
        calc 1 + y ^ 2 * (1 - s * y)⁻¹
            = (1 - s * y) * (1 - s * y)⁻¹ + y ^ 2 * (1 - s * y)⁻¹ := by
                rw [mul_inv_cancel_of_constantCoeff_one _ h2c]
          _ = (1 - s * y + y ^ 2) * (1 - s * y)⁻¹ := by ring
      rw [hsub, ← mul_assoc, h1, mul_inv_cancel_of_constantCoeff_one _ h2c]
    calc (1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹)⁻¹
        = (1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹)⁻¹ * 1 := (mul_one _).symm
      _ = (1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹)⁻¹ *
            ((1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹) * (1 + y ^ 2 * (1 - s * y)⁻¹)) := by rw [hmul]
      _ = ((1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹)⁻¹ * (1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹)) *
            (1 + y ^ 2 * (1 - s * y)⁻¹) := by ring
      _ = 1 + y ^ 2 * (1 - s * y)⁻¹ := by
          rw [inv_mul_cancel_of_constantCoeff_one _ h3c, one_mul]
  have hsqinv : ((1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹) ^ 2)⁻¹ =
      ((1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹)⁻¹) ^ 2 := by
    have hc2 : MvPowerSeries.constantCoeff ((1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹) ^ 2) = 1 := by
      simp [s, y]
    have hmul : (1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹) ^ 2 *
        ((1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹)⁻¹) ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel_of_constantCoeff_one _ h3c, one_pow]
    calc ((1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹) ^ 2)⁻¹
        = ((1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹) ^ 2)⁻¹ *
            ((1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹) ^ 2 *
              ((1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹)⁻¹) ^ 2) := by rw [hmul, mul_one]
      _ = (((1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹) ^ 2)⁻¹ *
            (1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹) ^ 2) *
            ((1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹)⁻¹) ^ 2 := by ring
      _ = ((1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹)⁻¹) ^ 2 := by
          rw [inv_mul_cancel_of_constantCoeff_one _ hc2, one_mul]
  have hsq2 : ((1 - s * y)⁻¹) ^ 2 = ((1 - s * y) ^ 2)⁻¹ := by
    have hc2 : MvPowerSeries.constantCoeff ((1 - s * y) ^ 2) = 1 := by simp [s, y]
    have hmul : (1 - s * y) ^ 2 * ((1 - s * y)⁻¹) ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel_of_constantCoeff_one _ h2c, one_pow]
    calc ((1 - s * y)⁻¹) ^ 2
        = 1 * ((1 - s * y)⁻¹) ^ 2 := (one_mul _).symm
      _ = (((1 - s * y) ^ 2)⁻¹ * (1 - s * y) ^ 2) * ((1 - s * y)⁻¹) ^ 2 := by
          rw [inv_mul_cancel_of_constantCoeff_one _ hc2]
      _ = ((1 - s * y) ^ 2)⁻¹ * ((1 - s * y) ^ 2 * ((1 - s * y)⁻¹) ^ 2) := by ring
      _ = ((1 - s * y) ^ 2)⁻¹ := by rw [hmul, mul_one]
  rw [hsqinv, hinv]
  calc (1 + y ^ 2 * (1 - s * y)⁻¹) ^ 2
      = 1 + 2 * y ^ 2 * (1 - s * y)⁻¹ + y ^ 4 * ((1 - s * y)⁻¹) ^ 2 := by ring
    _ = 1 + 2 * y ^ 2 * (1 - s * y)⁻¹ + y ^ 4 * ((1 - s * y) ^ 2)⁻¹ := by rw [hsq2]

/-- Coefficients of `Q = (1 - w*s*y + w^2*y^2)⁻¹ - 1`. -/
private theorem coeff_Q (e : Fin 3 →₀ ℕ) :
    let s : Q3 := MvPowerSeries.X 0
    let w : Q3 := MvPowerSeries.X 1
    let y : Q3 := MvPowerSeries.X 2
    MvPowerSeries.coeff e ((1 - w * s * y + w ^ 2 * y ^ 2)⁻¹ - 1) =
      if 1 ≤ e 1 ∧ e 2 = e 1 ∧ e 0 ≤ e 1 ∧ 2 ∣ (e 1 - e 0) then
        (-1 : ℚ) ^ ((e 1 - e 0) / 2) * (Nat.choose (e 1 - (e 1 - e 0) / 2) ((e 1 - e 0) / 2) : ℚ)
      else 0 := by
  intro s w y
  let u : Q3 := w * s * y - w ^ 2 * y ^ 2
  have hu0 : MvPowerSeries.constantCoeff u = 0 := by simp [u, s, w, y]
  have hsub : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero hu0
  have heq : 1 - w * s * y + w ^ 2 * y ^ 2 = 1 - u := by simp only [u]; ring
  rw [heq, inv_one_sub_eq_subst u hu0, map_sub, PowerSeries.coeff_subst hsub]
  -- Compute `coeff e (u ^ d)` for each `d : ℕ`.
  have hcoeff_ud : ∀ d : ℕ, MvPowerSeries.coeff e (u ^ d) =
      if e 2 = e 1 ∧ e 0 ≤ d ∧ d ≤ e 1 ∧ e 0 + e 1 = 2 * d then
        (-1 : ℚ) ^ (e 1 - d) * (Nat.choose d (e 1 - d) : ℚ)
      else 0 := by
    intro d
    have hud : u ^ d = ∑ b ∈ range (d + 1),
        ((-1 : ℚ) ^ b * (Nat.choose d b : ℚ)) •
          (s ^ (d - b) * w ^ (d + b) * y ^ (d + b)) := by
      have hfac : u = (w * y) * (-(w * y) + s) := by simp only [u]; ring
      rw [hfac, mul_pow, add_pow]
      rw [mul_sum]
      apply sum_congr rfl
      intro b hb
      have hbd : b ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hb)
      have h1 : (-(w * y)) ^ b = (-1 : ℚ) ^ b • (w ^ b * y ^ b) := by
        rw [neg_eq_neg_one_mul, mul_pow, mul_pow]
        simp [Algebra.smul_def]
      rw [h1]
      rw [show (Nat.choose d b : Q3) = (Nat.choose d b : ℚ) • (1 : Q3) by
        simp [Algebra.smul_def]]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_one]
      congr 1
      · ring
      · rw [mul_pow, pow_add, pow_add]; ring
    rw [hud, map_sum]
    dsimp only [s, w, y]
    simp_rw [map_smul, smul_eq_mul, coeff_X_pow_mul]
    by_cases hcond : e 2 = e 1 ∧ e 0 ≤ d ∧ d ≤ e 1 ∧ e 0 + e 1 = 2 * d
    · rw [ite_eq_left hcond]
      have hb_mem : e 1 - d ∈ range (d + 1) := mem_range.mpr (by omega)
      rw [sum_eq_single (e 1 - d)]
      · have hidx : e = idx (d - (e 1 - d)) (d + (e 1 - d)) (d + (e 1 - d)) := by
          ext i; fin_cases i <;> simp [idx] <;> omega
        rw [ite_eq_left hidx, mul_one]
      · intro b _ hne
        have hne_idx : e ≠ idx (d - b) (d + b) (d + b) := by
          intro h
          have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h
          rw [idx_apply_one] at this; omega
        rw [ite_eq_right hne_idx, mul_zero]
      · intro h; exact False.elim (h hb_mem)
    · rw [ite_eq_right hcond]
      apply sum_eq_zero
      intro b hb
      have hbd : b ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hb)
      have hne_idx : e ≠ idx (d - b) (d + b) (d + b) := by
        intro h
        have h0 : e 0 = d - b := by simpa [idx_apply_zero] using congrArg (fun f => f 0) h
        have h1 : e 1 = d + b := by simpa [idx_apply_one] using congrArg (fun f => f 1) h
        have h2 : e 2 = d + b := by simpa [idx_apply_two] using congrArg (fun f => f 2) h
        exact hcond ⟨by omega, by omega, by omega, by omega⟩
      rw [ite_eq_right hne_idx, mul_zero]
  simp_rw [PowerSeries.coeff_mk, one_smul, hcoeff_ud]
  by_cases h1 : 1 ≤ e 1 ∧ e 2 = e 1 ∧ e 0 ≤ e 1 ∧ 2 ∣ (e 1 - e 0)
  · rw [ite_eq_left h1]
    have he0 : e ≠ 0 := by
      intro h; have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h; simp at this; omega
    rw [MvPowerSeries.coeff_one, ite_eq_right he0, sub_zero]
    let d0 := e 1 - (e 1 - e 0) / 2
    rw [finsum_eq_single _ d0]
    · have hc : e 2 = e 1 ∧ e 0 ≤ d0 ∧ d0 ≤ e 1 ∧ e 0 + e 1 = 2 * d0 := by
        obtain ⟨k, hk⟩ := h1.2.2.2; dsimp [d0]; omega
      rw [ite_eq_left hc]
      have hsub' : e 1 - d0 = (e 1 - e 0) / 2 := by
        obtain ⟨k, hk⟩ := h1.2.2.2; dsimp [d0]; omega
      rw [hsub']
    · intro d hd
      have hnot : ¬(e 2 = e 1 ∧ e 0 ≤ d ∧ d ≤ e 1 ∧ e 0 + e 1 = 2 * d) := by
        obtain ⟨k, hk⟩ := h1.2.2.2; dsimp [d0] at hd; omega
      rw [ite_eq_right hnot]
  · rw [ite_eq_right h1]
    by_cases he0 : e = 0
    · subst he0
      rw [MvPowerSeries.coeff_one, ite_eq_left rfl]
      rw [finsum_eq_single _ 0]
      · simp
      · intro d hd
        have : ¬((0 : Fin 3 →₀ ℕ) 2 = (0 : Fin 3 →₀ ℕ) 1 ∧ (0 : Fin 3 →₀ ℕ) 0 ≤ d ∧
            d ≤ (0 : Fin 3 →₀ ℕ) 1 ∧ (0 : Fin 3 →₀ ℕ) 0 + (0 : Fin 3 →₀ ℕ) 1 = 2 * d) := by
          simp; omega
        rw [ite_eq_right this]
    · rw [MvPowerSeries.coeff_one, ite_eq_right he0, sub_zero]
      apply finsum_eq_zero_of_forall_eq_zero
      intro d
      split_ifs with hc
      · exfalso
        apply h1
        have hpos : 1 ≤ e 1 := by
          by_contra h0
          have : e 1 = 0 := by omega
          have : e 0 = 0 := by omega
          have : e 2 = 0 := by omega
          exact he0 (by rw [finsupp_eq_idx e, idx_eq_zero_iff]; omega)
        exact ⟨hpos, hc.1, by omega, ⟨e 1 - d, by omega⟩⟩
      · rfl

private theorem coeff_inv_one_sub_sy (e : Fin 3 →₀ ℕ) :
    let s : Q3 := MvPowerSeries.X 0
    let y : Q3 := MvPowerSeries.X 2
    MvPowerSeries.coeff e ((1 - s * y)⁻¹) = if e 1 = 0 ∧ e 0 = e 2 then 1 else 0 := by
  intro s y
  have hu0 : MvPowerSeries.constantCoeff (s * y) = 0 := by simp [s, y]
  have hsub : PowerSeries.HasSubst (s * y) := PowerSeries.HasSubst.of_constantCoeff_zero hu0
  rw [inv_one_sub_eq_subst (s * y) hu0, PowerSeries.coeff_subst hsub]
  have hpow : ∀ d : ℕ, MvPowerSeries.coeff e ((s * y) ^ d) = if e = idx d 0 d then 1 else 0 := by
    intro d
    have : (s * y) ^ d = s ^ d * (MvPowerSeries.X 1 : Q3) ^ 0 * y ^ d := by
      rw [mul_pow, pow_zero, mul_one]
    rw [this, coeff_X_pow_mul]
  simp_rw [PowerSeries.coeff_mk, one_smul, hpow]
  by_cases hc : e 1 = 0 ∧ e 0 = e 2
  · rw [ite_eq_left hc, finsum_eq_single _ (e 0)]
    · have heq : e = idx (e 0) 0 (e 0) := by
        ext i; fin_cases i <;> simp [idx, hc.1, hc.2]
      rw [ite_eq_left heq]
    · intro d hd
      have hne : e ≠ idx d 0 d := fun h => hd (by
        have := congrArg (fun f => f 0) h; rw [idx_apply_zero] at this; omega)
      rw [ite_eq_right hne]
  · rw [ite_eq_right hc]
    apply finsum_eq_zero_of_forall_eq_zero
    intro d
    have hne : e ≠ idx d 0 d := fun h => hc ⟨by
      simpa [idx_apply_one] using congrArg (fun f => f 1) h, by
      have h0 := congrArg (fun f => f 0) h; have h2 := congrArg (fun f => f 2) h
      simp only [idx_apply_zero, idx_apply_two] at h0 h2; omega⟩
    rw [ite_eq_right hne]

private theorem coeff_inv_one_sub_sy_sq (e : Fin 3 →₀ ℕ) :
    let s : Q3 := MvPowerSeries.X 0
    let y : Q3 := MvPowerSeries.X 2
    MvPowerSeries.coeff e (((1 - s * y) ^ 2)⁻¹) =
      if e 1 = 0 ∧ e 0 = e 2 then ((e 0 + 1 : ℕ) : ℚ) else 0 := by
  intro s y
  have hu0 : MvPowerSeries.constantCoeff (s * y) = 0 := by simp [s, y]
  have hsub : PowerSeries.HasSubst (s * y) := PowerSeries.HasSubst.of_constantCoeff_zero hu0
  rw [inv_one_sub_sq_eq_subst (s * y) hu0, PowerSeries.coeff_subst hsub]
  have hpow : ∀ d : ℕ, MvPowerSeries.coeff e ((s * y) ^ d) = if e = idx d 0 d then 1 else 0 := by
    intro d
    have : (s * y) ^ d = s ^ d * (MvPowerSeries.X 1 : Q3) ^ 0 * y ^ d := by
      rw [mul_pow, pow_zero, mul_one]
    rw [this, coeff_X_pow_mul]
  simp_rw [PowerSeries.coeff_mk, smul_eq_mul, hpow]
  by_cases hc : e 1 = 0 ∧ e 0 = e 2
  · rw [ite_eq_left hc, finsum_eq_single _ (e 0)]
    · have heq : e = idx (e 0) 0 (e 0) := by
        ext i; fin_cases i <;> simp [idx, hc.1, hc.2]
      rw [ite_eq_left heq, mul_one]
    · intro d hd
      have hne : e ≠ idx d 0 d := fun h => hd (by
        have := congrArg (fun f => f 0) h; rw [idx_apply_zero] at this; omega)
      rw [ite_eq_right hne, mul_zero]
  · rw [ite_eq_right hc]
    apply finsum_eq_zero_of_forall_eq_zero
    intro d
    have hne : e ≠ idx d 0 d := fun h => hc ⟨by
      simpa [idx_apply_one] using congrArg (fun f => f 1) h, by
      have h0 := congrArg (fun f => f 0) h; have h2 := congrArg (fun f => f 2) h
      simp only [idx_apply_zero, idx_apply_two] at h0 h2; omega⟩
    rw [ite_eq_right hne, mul_zero]

private theorem coeff_y_pow_mul (r : ℕ) (f : Q3) (e : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff e ((MvPowerSeries.X 2 : Q3) ^ r * f) =
      if r ≤ e 2 then MvPowerSeries.coeff (idx (e 0) (e 1) (e 2 - r)) f else 0 := by
  have h : (MvPowerSeries.X 2 : Q3) ^ r = MvPowerSeries.monomial (idx 0 0 r) (1 : ℚ) := by
    simp [MvPowerSeries.X, MvPowerSeries.monomial_pow, idx]
  rw [h, MvPowerSeries.coeff_mul]
  by_cases hr : r ≤ e 2
  · rw [ite_eq_left hr]
    let d := idx (e 0) (e 1) (e 2 - r)
    have hsum : idx 0 0 r + d = e := by
      ext i; fin_cases i
      · simp [d, idx]
      · simp [d, idx]
      · simp [d, idx]; omega
    rw [sum_eq_single (idx 0 0 r, d)]
    · rw [MvPowerSeries.coeff_monomial, ite_eq_left rfl, one_mul]
    · intro x hx hne
      have hx1ne : x.1 ≠ idx 0 0 r := by
        intro hx1
        apply hne
        have hmem := Finset.mem_antidiagonal.mp hx
        have hx2 : x.2 = d := by
          have : idx 0 0 r + x.2 = idx 0 0 r + d :=
            calc idx 0 0 r + x.2 = x.1 + x.2 := by rw [hx1]
              _ = e := hmem
              _ = idx 0 0 r + d := hsum.symm
          exact add_left_cancel this
        exact Prod.ext hx1 hx2
      rw [MvPowerSeries.coeff_monomial, ite_eq_right hx1ne, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr hsum))
  · rw [ite_eq_right hr]
    apply sum_eq_zero
    intro x hx
    have hmem := Finset.mem_antidiagonal.mp hx
    have hne : x.1 ≠ idx 0 0 r := by
      intro h1
      have h2 := congrArg (fun g : Fin 3 →₀ ℕ => g 2) hmem
      simp only [Finsupp.add_apply, h1, idx_apply_two] at h2; omega
    rw [MvPowerSeries.coeff_monomial, ite_eq_right hne, zero_mul]

/-- Exact coefficient of `G` in Theorem 1. -/
private theorem coeff_G (a p m : ℕ) :
    let s : Q3 := MvPowerSeries.X 0
    let w : Q3 := MvPowerSeries.X 1
    let y : Q3 := MvPowerSeries.X 2
    let G : Q3 :=
      ((1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹) ^ 2)⁻¹ * ((1 - w * s * y + w ^ 2 * y ^ 2)⁻¹ - 1)
    MvPowerSeries.coeff (idx a p m) G =
      if 1 ≤ p ∧ p ≤ m ∧ a ≤ m ∧ 2 ∣ (m - a) then
        (if m = p then
          (-1 : ℚ) ^ ((p - a) / 2) * (Nat.choose (p - (p - a) / 2) ((p - a) / 2) : ℚ)
        else 0) +
        (if p + 2 ≤ m ∧ m - 2 - p ≤ a ∧ a ≤ m - 2 then
          2 * ((-1 : ℚ) ^ ((m - 2 - a) / 2) *
            (Nat.choose (p - (m - 2 - a) / 2) ((m - 2 - a) / 2) : ℚ))
        else 0) +
        (if p + 4 ≤ m ∧ m - 4 - p ≤ a ∧ a ≤ m - 4 then
          ((m - 3 - p : ℕ) : ℚ) * ((-1 : ℚ) ^ ((m - 4 - a) / 2) *
            (Nat.choose (p - (m - 4 - a) / 2) ((m - 4 - a) / 2) : ℚ))
        else 0)
      else 0 := by
  intro s w y G
  let Q : Q3 := (1 - w * s * y + w ^ 2 * y ^ 2)⁻¹ - 1
  have hG : G = Q + (2 : ℚ) • (y ^ 2 * ((1 - s * y)⁻¹ * Q)) +
      y ^ 4 * (((1 - s * y) ^ 2)⁻¹ * Q) := by
    dsimp only [G, Q]
    rw [G_factor_eq]
    simp only [Algebra.smul_def, map_ofNat]
    ring
  rw [hG, map_add, map_add, map_smul, smul_eq_mul, coeff_y_pow_mul 2, coeff_y_pow_mul 4]
  -- Evaluate each of the 3 summands!
  have hterm0 : MvPowerSeries.coeff (idx a p m) Q =
      if 1 ≤ p ∧ m = p ∧ a ≤ p ∧ 2 ∣ (p - a) then
        (-1 : ℚ) ^ ((p - a) / 2) * (Nat.choose (p - (p - a) / 2) ((p - a) / 2) : ℚ)
      else 0 := by
    simpa [Q, idx_apply_zero, idx_apply_one, idx_apply_two] using coeff_Q (idx a p m)
  have hterm1 : ∀ m' : ℕ, MvPowerSeries.coeff (idx a p m') ((1 - s * y)⁻¹ * Q) =
      if 1 ≤ p ∧ p ≤ m' ∧ m' - p ≤ a ∧ a ≤ m' ∧ 2 ∣ (m' - a) then
        (-1 : ℚ) ^ ((m' - a) / 2) * (Nat.choose (p - (m' - a) / 2) ((m' - a) / 2) : ℚ)
      else 0 := by
    intro m'
    rw [MvPowerSeries.coeff_mul]
    by_cases hc : 1 ≤ p ∧ p ≤ m' ∧ m' - p ≤ a ∧ a ≤ m' ∧ 2 ∣ (m' - a)
    · rw [ite_eq_left hc]
      let u1 := idx (m' - p) 0 (m' - p)
      let u2 := idx (a - (m' - p)) p p
      have hsum : u1 + u2 = idx a p m' := by
        rw [idx_add]; congr 1 <;> omega
      rw [sum_eq_single (u1, u2)]
      · rw [coeff_inv_one_sub_sy, coeff_Q]
        have h1 : u1 1 = 0 ∧ u1 0 = u1 2 := by
          simp [u1, idx_apply_zero, idx_apply_one, idx_apply_two]
        have h2 : 1 ≤ u2 1 ∧ u2 2 = u2 1 ∧ u2 0 ≤ u2 1 ∧ 2 ∣ (u2 1 - u2 0) := by
          simp only [u2, idx_apply_zero, idx_apply_one, idx_apply_two]
          refine ⟨hc.1, trivial, by omega, ?_⟩
          have : p - (a - (m' - p)) = m' - a := by omega
          rw [this]; exact hc.2.2.2.2
        rw [ite_eq_left h1, ite_eq_left h2, one_mul]
        simp only [u2, idx_apply_zero, idx_apply_one]
        have : p - (a - (m' - p)) = m' - a := by omega
        rw [this]
      · intro x hx hne
        have hmem := Finset.mem_antidiagonal.mp hx
        rw [coeff_inv_one_sub_sy, coeff_Q]
        split_ifs with h1 h2
        · exfalso; apply hne
          have hx0 := congrArg (fun g : Fin 3 →₀ ℕ => g 0) hmem
          have hx1 := congrArg (fun g : Fin 3 →₀ ℕ => g 1) hmem
          have hx2 := congrArg (fun g : Fin 3 →₀ ℕ => g 2) hmem
          simp only [Finsupp.add_apply, idx_apply_zero, idx_apply_one, idx_apply_two] at hx0 hx1 hx2
          refine Prod.ext ?_ ?_
          · rw [finsupp_eq_idx x.1]; dsimp [u1]; congr 1 <;> omega
          · rw [finsupp_eq_idx x.2]; dsimp [u2]; congr 1 <;> omega
        · ring
        · ring
        · ring
      · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr hsum))
    · rw [ite_eq_right hc]
      apply sum_eq_zero
      intro x hx
      have hmem := Finset.mem_antidiagonal.mp hx
      rw [coeff_inv_one_sub_sy, coeff_Q]
      split_ifs with h1 h2
      · exfalso; apply hc
        have hx0 := congrArg (fun g : Fin 3 →₀ ℕ => g 0) hmem
        have hx1 := congrArg (fun g : Fin 3 →₀ ℕ => g 1) hmem
        have hx2 := congrArg (fun g : Fin 3 →₀ ℕ => g 2) hmem
        simp only [Finsupp.add_apply, idx_apply_zero, idx_apply_one, idx_apply_two] at hx0 hx1 hx2
        refine ⟨by omega, by omega, by omega, by omega, ?_⟩
        have : m' - a = x.2 1 - x.2 0 := by omega
        rw [this]; exact h2.2.2.2
      · ring
      · ring
      · ring
  have hterm2 : ∀ m' : ℕ, MvPowerSeries.coeff (idx a p m') (((1 - s * y) ^ 2)⁻¹ * Q) =
      if 1 ≤ p ∧ p ≤ m' ∧ m' - p ≤ a ∧ a ≤ m' ∧ 2 ∣ (m' - a) then
        ((m' - p + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ ((m' - a) / 2) *
          (Nat.choose (p - (m' - a) / 2) ((m' - a) / 2) : ℚ))
      else 0 := by
    intro m'
    rw [MvPowerSeries.coeff_mul]
    by_cases hc : 1 ≤ p ∧ p ≤ m' ∧ m' - p ≤ a ∧ a ≤ m' ∧ 2 ∣ (m' - a)
    · rw [ite_eq_left hc]
      let u1 := idx (m' - p) 0 (m' - p)
      let u2 := idx (a - (m' - p)) p p
      have hsum : u1 + u2 = idx a p m' := by
        rw [idx_add]; congr 1 <;> omega
      rw [sum_eq_single (u1, u2)]
      · rw [coeff_inv_one_sub_sy_sq, coeff_Q]
        have h1 : u1 1 = 0 ∧ u1 0 = u1 2 := by
          simp [u1, idx_apply_zero, idx_apply_one, idx_apply_two]
        have h2 : 1 ≤ u2 1 ∧ u2 2 = u2 1 ∧ u2 0 ≤ u2 1 ∧ 2 ∣ (u2 1 - u2 0) := by
          simp only [u2, idx_apply_zero, idx_apply_one, idx_apply_two]
          refine ⟨hc.1, trivial, by omega, ?_⟩
          have : p - (a - (m' - p)) = m' - a := by omega
          rw [this]; exact hc.2.2.2.2
        rw [ite_eq_left h1, ite_eq_left h2]
        simp only [u1, u2, idx_apply_zero, idx_apply_one]
        have : p - (a - (m' - p)) = m' - a := by omega
        rw [this]
      · intro x hx hne
        have hmem := Finset.mem_antidiagonal.mp hx
        rw [coeff_inv_one_sub_sy_sq, coeff_Q]
        split_ifs with h1 h2
        · exfalso; apply hne
          have hx0 := congrArg (fun g : Fin 3 →₀ ℕ => g 0) hmem
          have hx1 := congrArg (fun g : Fin 3 →₀ ℕ => g 1) hmem
          have hx2 := congrArg (fun g : Fin 3 →₀ ℕ => g 2) hmem
          simp only [Finsupp.add_apply, idx_apply_zero, idx_apply_one, idx_apply_two] at hx0 hx1 hx2
          refine Prod.ext ?_ ?_
          · rw [finsupp_eq_idx x.1]; dsimp [u1]; congr 1 <;> omega
          · rw [finsupp_eq_idx x.2]; dsimp [u2]; congr 1 <;> omega
        · ring
        · ring
        · ring
      · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr hsum))
    · rw [ite_eq_right hc]
      apply sum_eq_zero
      intro x hx
      have hmem := Finset.mem_antidiagonal.mp hx
      rw [coeff_inv_one_sub_sy_sq, coeff_Q]
      split_ifs with h1 h2
      · exfalso; apply hc
        have hx0 := congrArg (fun g : Fin 3 →₀ ℕ => g 0) hmem
        have hx1 := congrArg (fun g : Fin 3 →₀ ℕ => g 1) hmem
        have hx2 := congrArg (fun g : Fin 3 →₀ ℕ => g 2) hmem
        simp only [Finsupp.add_apply, idx_apply_zero, idx_apply_one, idx_apply_two] at hx0 hx1 hx2
        refine ⟨by omega, by omega, by omega, by omega, ?_⟩
        have : m' - a = x.2 1 - x.2 0 := by omega
        rw [this]; exact h2.2.2.2
      · ring
      · ring
      · ring
  simp only [idx_apply_zero, idx_apply_one, idx_apply_two]
  rw [hterm0, hterm1 (m - 2), hterm2 (m - 4)]
  by_cases hmain : 1 ≤ p ∧ p ≤ m ∧ a ≤ m ∧ 2 ∣ (m - a)
  · rw [ite_eq_left hmain]
    congr 1
    · congr 1
      · by_cases hmp : m = p
        · rw [ite_eq_left hmp, ite_eq_left ⟨hmain.1, hmp, by omega, hmp ▸ hmain.2.2.2⟩]
        · rw [ite_eq_right hmp, ite_eq_right (fun h => hmp h.2.1)]
      · by_cases h1 : p + 2 ≤ m ∧ m - 2 - p ≤ a ∧ a ≤ m - 2
        · rw [ite_eq_left h1, ite_eq_left (by omega : 2 ≤ m)]
          have hdiv : 2 ∣ (m - 2 - a) := by
            obtain ⟨k, hk⟩ := hmain.2.2.2; exact ⟨k - 1, by omega⟩
          rw [ite_eq_left ⟨hmain.1, by omega, h1.2.1, h1.2.2, hdiv⟩]
        · rw [ite_eq_right h1]
          split_ifs with h2 h3
          · exfalso; exact h1 ⟨by omega, h3.2.2.1, h3.2.2.2.1⟩
          · ring
          · ring
    · by_cases h2 : p + 4 ≤ m ∧ m - 4 - p ≤ a ∧ a ≤ m - 4
      · rw [ite_eq_left h2, ite_eq_left (by omega : 4 ≤ m)]
        have hdiv : 2 ∣ (m - 4 - a) := by
          obtain ⟨k, hk⟩ := hmain.2.2.2; exact ⟨k - 2, by omega⟩
        rw [ite_eq_left ⟨hmain.1, by omega, h2.2.1, h2.2.2, hdiv⟩]
        have : m - 4 - p + 1 = m - 3 - p := by omega
        rw [this]
      · rw [ite_eq_right h2]
        split_ifs with h3 h4
        · exfalso; exact h2 ⟨by omega, h4.2.2.1, h4.2.2.2.1⟩
        · rfl
        · rfl
  · rw [ite_eq_right hmain]
    have h0 : ¬(1 ≤ p ∧ m = p ∧ a ≤ p ∧ 2 ∣ (p - a)) := fun h =>
      hmain ⟨h.1, by omega, by omega, h.2.1.symm ▸ h.2.2.2⟩
    have h1 : ¬(2 ≤ m ∧ 1 ≤ p ∧ p ≤ m - 2 ∧ m - 2 - p ≤ a ∧ a ≤ m - 2 ∧ 2 ∣ (m - 2 - a)) := by
      rintro ⟨hm2, hp1, hpm, _, ham, hdiv⟩
      obtain ⟨k, hk⟩ := hdiv
      exact hmain ⟨hp1, by omega, by omega, ⟨k + 1, by omega⟩⟩
    have h2 : ¬(4 ≤ m ∧ 1 ≤ p ∧ p ≤ m - 4 ∧ m - 4 - p ≤ a ∧ a ≤ m - 4 ∧ 2 ∣ (m - 4 - a)) := by
      rintro ⟨hm4, hp1, hpm, _, ham, hdiv⟩
      obtain ⟨k, hk⟩ := hdiv
      exact hmain ⟨hp1, by omega, by omega, ⟨k + 2, by omega⟩⟩
    rw [ite_eq_right h0]
    have h1' : (if 2 ≤ m then
        if 1 ≤ p ∧ p ≤ m - 2 ∧ m - 2 - p ≤ a ∧ a ≤ m - 2 ∧ 2 ∣ (m - 2 - a) then
          (-1 : ℚ) ^ ((m - 2 - a) / 2) *
            (Nat.choose (p - (m - 2 - a) / 2) ((m - 2 - a) / 2) : ℚ)
        else 0
      else 0) = 0 := by
      split_ifs with ha hb
      · exact False.elim (h1 ⟨ha, hb⟩)
      · rfl
      · rfl
    have h2' : (if 4 ≤ m then
        if 1 ≤ p ∧ p ≤ m - 4 ∧ m - 4 - p ≤ a ∧ a ≤ m - 4 ∧ 2 ∣ (m - 4 - a) then
          ((m - 4 - p + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ ((m - 4 - a) / 2) *
            (Nat.choose (p - (m - 4 - a) / 2) ((m - 4 - a) / 2) : ℚ))
        else 0
      else 0) = 0 := by
      split_ifs with ha hb
      · exact False.elim (h2 ⟨ha, hb⟩)
      · rfl
      · rfl
    rw [h1', h2']
    ring

/-- Sum of `D k * [s^(2k) w^p y^(2n)] G` equals `bubbleCount n p`. -/
private theorem sum_D_coeff_G_even (n p : ℕ) :
    let s : Q3 := MvPowerSeries.X 0
    let w : Q3 := MvPowerSeries.X 1
    let y : Q3 := MvPowerSeries.X 2
    let G : Q3 :=
      ((1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹) ^ 2)⁻¹ * ((1 - w * s * y + w ^ 2 * y ^ 2)⁻¹ - 1)
    (∑ᶠ k : ℕ, D k * MvPowerSeries.coeff (idx (2 * k) p (2 * n)) G) = bubbleCount n p := by
  intro s w y G
  have hzero_gt : ∀ k : ℕ, k ∉ range (n + 1) →
      D k * MvPowerSeries.coeff (idx (2 * k) p (2 * n)) G = 0 := by
    intro k hk
    rw [mem_range] at hk
    rw [coeff_G, ite_eq_right (by omega), mul_zero]
  rw [finsum_eq_sum_of_support_subset _ (fun k hk => by
    by_contra hnot; exact hk (hzero_gt k hnot))]
  by_cases hp1 : 1 ≤ p
  · by_cases hp2 : p ≤ 2 * n
    · rw [bubbleCount_eq_sum n p hp1 hp2]
      -- Expand `coeff_G` for `k ∈ range (n + 1)` and match the three terms by reindexing `b`.
      have hterm : ∀ k ∈ range (n + 1),
          D k * MvPowerSeries.coeff (idx (2 * k) p (2 * n)) G =
          (if p = 2 * n then
            D k * ((-1 : ℚ) ^ (n - k) * (Nat.choose (p - (n - k)) (n - k) : ℚ))
          else 0) +
          (if p ≤ 2 * n - 2 ∧ 2 * n - 2 - p ≤ 2 * k ∧ k ≤ n - 1 then
            D k * (2 * ((-1 : ℚ) ^ (n - 1 - k) *
              (Nat.choose (p - (n - 1 - k)) (n - 1 - k) : ℚ)))
          else 0) +
          (if p ≤ 2 * n - 4 ∧ 2 * n - 4 - p ≤ 2 * k ∧ k ≤ n - 2 then
            D k * (((2 * n - 3 - p : ℕ) : ℚ) * ((-1 : ℚ) ^ (n - 2 - k) *
              (Nat.choose (p - (n - 2 - k)) (n - 2 - k) : ℚ)))
          else 0) := by
        intro k hk
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rw [coeff_G, ite_eq_left ⟨hp1, hp2, by omega, ⟨n - k, by omega⟩⟩, mul_add, mul_add]
        congr 1
        · congr 1
          · by_cases hpeq : p = 2 * n
            · rw [ite_eq_left hpeq.symm, ite_eq_left hpeq]
              have hdiv : (p - 2 * k) / 2 = n - k := by omega
              rw [hdiv]
            · rw [ite_eq_right (Ne.symm hpeq), ite_eq_right hpeq, mul_zero]
          · by_cases h1 : p ≤ 2 * n - 2 ∧ 2 * n - 2 - p ≤ 2 * k ∧ k ≤ n - 1
            · rw [ite_eq_left ⟨by omega, h1.2.1, by omega⟩, ite_eq_left h1]
              have hdiv : (2 * n - 2 - 2 * k) / 2 = n - 1 - k := by omega
              rw [hdiv]
            · have h1' : ¬(p + 2 ≤ 2 * n ∧ 2 * n - 2 - p ≤ 2 * k ∧ 2 * k ≤ 2 * n - 2) := by omega
              rw [ite_eq_right h1', ite_eq_right h1, mul_zero]
        · by_cases h2 : p ≤ 2 * n - 4 ∧ 2 * n - 4 - p ≤ 2 * k ∧ k ≤ n - 2
          · rw [ite_eq_left ⟨by omega, h2.2.1, by omega⟩, ite_eq_left h2]
            have hdiv : (2 * n - 4 - 2 * k) / 2 = n - 2 - k := by omega
            rw [hdiv]
          · have h2' : ¬(p + 4 ≤ 2 * n ∧ 2 * n - 4 - p ≤ 2 * k ∧ 2 * k ≤ 2 * n - 4) := by omega
            rw [ite_eq_right h2', ite_eq_right h2, mul_zero]
      rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib]
      have hrhs : ∑ b ∈ range (p / 2 + 1), (-1 : ℚ) ^ b * (Nat.choose (p - b) b : ℚ) *
            ((if p = 2 * n then D (n - b) else 0) +
             (if p ≤ 2 * n - 2 then 2 * D (n - 1 - b) else 0) +
             (if p ≤ 2 * n - 4 then ((2 * n - 3 - p : ℕ) : ℚ) * D (n - 2 - b) else 0)) =
          (∑ b ∈ range (p / 2 + 1),
            if p = 2 * n then (-1 : ℚ) ^ b * (Nat.choose (p - b) b : ℚ) * D (n - b) else 0) +
          (∑ b ∈ range (p / 2 + 1),
            if p ≤ 2 * n - 2 then
              (-1 : ℚ) ^ b * (Nat.choose (p - b) b : ℚ) * (2 * D (n - 1 - b))
            else 0) +
          (∑ b ∈ range (p / 2 + 1),
            if p ≤ 2 * n - 4 then
              (-1 : ℚ) ^ b * (Nat.choose (p - b) b : ℚ) *
                (((2 * n - 3 - p : ℕ) : ℚ) * D (n - 2 - b))
            else 0) := by
        rw [← sum_add_distrib, ← sum_add_distrib]
        apply sum_congr rfl; intro b _; split_ifs <;> ring
      rw [hrhs]
      congr 1
      · congr 1
        · -- Term 0: `p = 2 * n`
          by_cases hpeq : p = 2 * n
          · simp only [ite_eq_left hpeq]
            have hrange : p / 2 + 1 = n + 1 := by omega
            rw [hrange]
            apply sum_nbij (fun k => n - k)
            · intro k hk; exact mem_range.mpr (by have := mem_range.mp hk; omega)
            · intro k₁ hk₁ k₂ hk₂ h
              dsimp at h
              have := mem_range.mp hk₁; have := mem_range.mp hk₂; omega
            · intro b hb
              have hbn := mem_range.mp hb
              exact ⟨n - b, mem_range.mpr (by omega), by dsimp; omega⟩
            · intro k hk
              have hkn := mem_range.mp hk
              rw [show n - (n - k) = k by omega]; ring
          · simp [hpeq]
        · -- Term 1: `p ≤ 2 * n - 2`
          by_cases hle : p ≤ 2 * n - 2
          · simp only [ite_eq_left hle]
            rw [← sum_filter]
            apply sum_nbij (fun k => n - 1 - k)
            · intro k hk
              have h1 := (mem_filter.mp hk).2
              exact mem_range.mpr (by omega)
            · intro k₁ hk₁ k₂ hk₂ h
              dsimp at h
              have h1 := (mem_filter.mp hk₁).2
              have h2 := (mem_filter.mp hk₂).2
              omega
            · intro b hb
              have hbp := mem_range.mp hb
              refine ⟨n - 1 - b, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩,
                by dsimp; omega⟩
            · intro k hk
              have h1 := (mem_filter.mp hk).2
              rw [show n - 1 - (n - 1 - k) = k by omega]; ring
          · simp [hle]
      · -- Term 2: `p ≤ 2 * n - 4`
        by_cases hle : p ≤ 2 * n - 4
        · simp only [ite_eq_left hle]
          rw [← sum_filter]
          apply sum_nbij (fun k => n - 2 - k)
          · intro k hk
            have h1 := (mem_filter.mp hk).2
            exact mem_range.mpr (by omega)
          · intro k₁ hk₁ k₂ hk₂ h
            dsimp at h
            have h1 := (mem_filter.mp hk₁).2
            have h2 := (mem_filter.mp hk₂).2
            omega
          · intro b hb
            have hbp := mem_range.mp hb
            refine ⟨n - 2 - b, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩,
              by dsimp; omega⟩
          · intro k hk
            have h1 := (mem_filter.mp hk).2
            rw [show n - 2 - (n - 2 - k) = k by omega]; ring
        · simp [hle]
    · rw [bubbleCount_eq_zero_of_gt (by omega), Nat.cast_zero]
      apply sum_eq_zero; intro k _; rw [coeff_G, ite_eq_right (by omega), mul_zero]
  · have hp0 : p = 0 := by omega
    subst hp0
    rw [bubbleCount_eq_zero_of_zero, Nat.cast_zero]
    apply sum_eq_zero; intro k _; rw [coeff_G, ite_eq_right (by omega), mul_zero]

/-! ### Part 3: Partial-fraction identity and Corollary 2 -/

/-- A power series in `Q3` is independent of `X 0` (`t`). -/
private def IndepT (f : Q3) : Prop :=
  ∀ e : Fin 3 →₀ ℕ, e 0 ≠ 0 → MvPowerSeries.coeff e f = 0

private theorem indepT_const (c : ℚ) : IndepT (MvPowerSeries.C c) := by
  intro e he
  rw [MvPowerSeries.coeff_C, ite_eq_right]
  intro h; exact he (by simp [h])

private theorem indepT_one : IndepT (1 : Q3) := by
  intro e he
  rw [MvPowerSeries.coeff_one, ite_eq_right]
  intro h; exact he (by simp [h])

private theorem indepT_w : IndepT (MvPowerSeries.X 1 : Q3) := by
  intro e he
  unfold MvPowerSeries.X
  rw [MvPowerSeries.coeff_monomial, ite_eq_right]
  intro h; apply he; rw [h]; simp

private theorem indepT_y : IndepT (MvPowerSeries.X 2 : Q3) := by
  intro e he
  unfold MvPowerSeries.X
  rw [MvPowerSeries.coeff_monomial, ite_eq_right]
  intro h; apply he; rw [h]; simp

private theorem indepT_add {f g : Q3} (hf : IndepT f) (hg : IndepT g) : IndepT (f + g) := by
  intro e he; rw [map_add, hf e he, hg e he, add_zero]

private theorem indepT_sub {f g : Q3} (hf : IndepT f) (hg : IndepT g) : IndepT (f - g) := by
  intro e he; rw [map_sub, hf e he, hg e he, sub_zero]

private theorem indepT_neg {f : Q3} (hf : IndepT f) : IndepT (-f) := by
  intro e he; rw [map_neg, hf e he, neg_zero]

private theorem indepT_mul {f g : Q3} (hf : IndepT f) (hg : IndepT g) : IndepT (f * g) := by
  intro e he
  rw [MvPowerSeries.coeff_mul]
  apply sum_eq_zero
  intro x hx
  have hmem := Finset.mem_antidiagonal.mp hx
  have h0 : x.1 0 + x.2 0 = e 0 := by simpa using congrArg (fun g : Fin 3 →₀ ℕ => g 0) hmem
  by_cases h1 : x.1 0 ≠ 0
  · rw [hf x.1 h1, zero_mul]
  · have h2 : x.2 0 ≠ 0 := by omega
    rw [hg x.2 h2, mul_zero]

private theorem indepT_pow {f : Q3} (hf : IndepT f) (k : ℕ) : IndepT (f ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact indepT_one
  | succ k ih => rw [pow_succ]; exact indepT_mul ih hf

private theorem indepT_inv_of_constantCoeff_one {f : Q3} (hf : IndepT f)
    (hc : MvPowerSeries.constantCoeff f = 1) : IndepT f⁻¹ := by
  have hu : f = 1 - (1 - f) := by ring
  have h1f_c : MvPowerSeries.constantCoeff (1 - f) = 0 := by simp [hc]
  have h1f_ind : IndepT (1 - f) := indepT_sub indepT_one hf
  have hsub : PowerSeries.HasSubst (1 - f) := PowerSeries.HasSubst.of_constantCoeff_zero h1f_c
  rw [hu, inv_one_sub_eq_subst (1 - f) h1f_c]
  intro e he
  rw [PowerSeries.coeff_subst hsub]
  apply finsum_eq_zero_of_forall_eq_zero
  intro d
  rw [PowerSeries.coeff_mk, one_smul, indepT_pow h1f_ind d e he]

private theorem coeff_mul_X0_pow {f : Q3} (hf : IndepT f) (k a p q : ℕ) :
    MvPowerSeries.coeff (idx a p q) (f * (MvPowerSeries.X 0 : Q3) ^ k) =
      if a = k then MvPowerSeries.coeff (idx 0 p q) f else 0 := by
  have hpow : (MvPowerSeries.X 0 : Q3) ^ k = MvPowerSeries.monomial (idx k 0 0) (1 : ℚ) := by
    simp [MvPowerSeries.X, MvPowerSeries.monomial_pow, idx]
  rw [hpow, MvPowerSeries.coeff_mul]
  by_cases hak : a = k
  · subst hak
    have hsum : idx 0 p q + idx a 0 0 = idx a p q := by rw [idx_add]; simp
    rw [ite_eq_left rfl, sum_eq_single (idx 0 p q, idx a 0 0)]
    · rw [MvPowerSeries.coeff_monomial, ite_eq_left rfl, mul_one]
    · intro x hx hne
      have hmem := Finset.mem_antidiagonal.mp hx
      by_cases hx2 : x.2 = idx a 0 0
      · exfalso; apply hne
        have : x.1 + idx a 0 0 = idx 0 p q + idx a 0 0 :=
          calc x.1 + idx a 0 0 = x.1 + x.2 := by rw [hx2]
            _ = idx a p q := hmem
            _ = idx 0 p q + idx a 0 0 := hsum.symm
        exact Prod.ext (add_right_cancel this) hx2
      · rw [MvPowerSeries.coeff_monomial, ite_eq_right hx2, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr hsum))
  · rw [ite_eq_right hak]
    apply sum_eq_zero
    intro x hx
    have hmem := Finset.mem_antidiagonal.mp hx
    by_cases hx2 : x.2 = idx k 0 0
    · have hx10 : x.1 0 ≠ 0 := by
        have h0 := congrArg (fun g : Fin 3 →₀ ℕ => g 0) hmem
        simp only [Finsupp.add_apply, hx2, idx_apply_zero] at h0; omega
      rw [hf x.1 hx10, zero_mul]
    · rw [MvPowerSeries.coeff_monomial, ite_eq_right hx2, mul_zero]

/-- For `h, z` independent of `t = X 0` and `f : PowerSeries ℚ`,
`coeff (idx a p q) (h * subst (z * t) f) = coeff a f * coeff (idx 0 p q) (h * z ^ a)`. -/
private theorem coeff_indepT_mul_subst_mul_X0 {h z : Q3} (hh : IndepT h) (hz : IndepT z)
    (f : PowerSeries ℚ) (a p q : ℕ) :
    MvPowerSeries.coeff (idx a p q) (h * PowerSeries.subst (z * MvPowerSeries.X 0) f) =
      PowerSeries.coeff a f * MvPowerSeries.coeff (idx 0 p q) (h * z ^ a) := by
  have hu0 : MvPowerSeries.constantCoeff (z * MvPowerSeries.X 0) = 0 := by simp
  have hsub : PowerSeries.HasSubst (z * MvPowerSeries.X 0) :=
    PowerSeries.HasSubst.of_constantCoeff_zero hu0
  have hsubst : ∀ e : Fin 3 →₀ ℕ,
      MvPowerSeries.coeff e (PowerSeries.subst (z * MvPowerSeries.X 0) f) =
      PowerSeries.coeff (e 0) f * MvPowerSeries.coeff (idx 0 (e 1) (e 2)) (z ^ (e 0)) := by
    intro e
    rw [PowerSeries.coeff_subst hsub]
    simp_rw [smul_eq_mul, mul_pow]
    rw [finsum_eq_single _ (e 0)]
    · rw [show MvPowerSeries.coeff e (z ^ e 0 * (MvPowerSeries.X 0 : Q3) ^ e 0) =
          MvPowerSeries.coeff (idx (e 0) (e 1) (e 2))
            (z ^ e 0 * (MvPowerSeries.X 0 : Q3) ^ e 0) by rw [← finsupp_eq_idx e],
        coeff_mul_X0_pow (indepT_pow hz (e 0)), ite_eq_left rfl]
    · intro d hd
      rw [show MvPowerSeries.coeff e (z ^ d * (MvPowerSeries.X 0 : Q3) ^ d) =
          MvPowerSeries.coeff (idx (e 0) (e 1) (e 2))
            (z ^ d * (MvPowerSeries.X 0 : Q3) ^ d) by rw [← finsupp_eq_idx e],
        coeff_mul_X0_pow (indepT_pow hz d), ite_eq_right (Ne.symm hd), mul_zero]
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, mul_sum]
  -- Filter LHS to `x.1 0 = 0` (terms with `x.1 0 ≠ 0` vanish by `hh`).
  have hfilt : ∑ x ∈ antidiagonal (idx a p q),
        MvPowerSeries.coeff x.1 h *
          MvPowerSeries.coeff x.2 (PowerSeries.subst (z * MvPowerSeries.X 0) f) =
      ∑ x ∈ (antidiagonal (idx a p q)).filter (fun x => x.1 0 = 0),
        MvPowerSeries.coeff x.1 h *
          MvPowerSeries.coeff x.2 (PowerSeries.subst (z * MvPowerSeries.X 0) f) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    split_ifs with h0
    · rfl
    · rw [hh x.1 h0, zero_mul]
  rw [hfilt]
  apply sum_nbij'
    (fun x : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ) => (x.1, idx 0 (x.2 1) (x.2 2)))
    (fun x : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ) => (x.1, idx a (x.2 1) (x.2 2)))
  · intro x hx
    obtain ⟨hmem, h10⟩ := mem_filter.mp hx
    rw [Finset.mem_antidiagonal] at hmem ⊢
    have h1 := congrArg (fun g : Fin 3 →₀ ℕ => g 1) hmem
    have h2 := congrArg (fun g : Fin 3 →₀ ℕ => g 2) hmem
    simp only [Finsupp.add_apply, idx_apply_one, idx_apply_two] at h1 h2
    ext i; fin_cases i
    · simp [h10, idx_apply_zero]
    · simp [idx_apply_one, h1]
    · simp [idx_apply_two, h2]
  · intro x hx
    rw [Finset.mem_antidiagonal] at hx
    have h0 := congrArg (fun g : Fin 3 →₀ ℕ => g 0) hx
    have h1 := congrArg (fun g : Fin 3 →₀ ℕ => g 1) hx
    have h2 := congrArg (fun g : Fin 3 →₀ ℕ => g 2) hx
    simp only [Finsupp.add_apply, idx_apply_zero, idx_apply_one, idx_apply_two] at h0 h1 h2
    refine mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, by dsimp; omega⟩
    ext i; fin_cases i
    · simp [idx_apply_zero]; omega
    · simp [idx_apply_one, h1]
    · simp [idx_apply_two, h2]
  · intro x hx
    obtain ⟨hmem, h10⟩ := mem_filter.mp hx
    rw [Finset.mem_antidiagonal] at hmem
    have h0 := congrArg (fun g : Fin 3 →₀ ℕ => g 0) hmem
    simp only [Finsupp.add_apply, idx_apply_zero] at h0
    refine Prod.ext rfl ?_
    ext i; fin_cases i
    · simp [idx]; omega
    · simp [idx]
    · simp [idx]
  · intro x hx
    rw [Finset.mem_antidiagonal] at hx
    have h0 := congrArg (fun g : Fin 3 →₀ ℕ => g 0) hx
    simp only [Finsupp.add_apply, idx_apply_zero] at h0
    refine Prod.ext rfl ?_
    ext i; fin_cases i
    · simp [idx]; omega
    · simp [idx]
    · simp [idx]
  · intro x hx
    obtain ⟨hmem, h10⟩ := mem_filter.mp hx
    rw [Finset.mem_antidiagonal] at hmem
    have h0 := congrArg (fun g : Fin 3 →₀ ℕ => g 0) hmem
    simp only [Finsupp.add_apply, idx_apply_zero] at h0
    have hx20 : x.2 0 = a := by omega
    rw [hsubst x.2, hx20]
    ring

/-- For `h, z` independent of `t = X 0`, evaluate `coeff (idx m p n)` of
`h * exp ((1/2) * (t^2 * z))`. -/
private theorem coeff_indepT_mul_exp {h z : Q3} (hh : IndepT h) (hz : IndepT z) (m p n : ℕ) :
    MvPowerSeries.coeff (idx m p n)
      (h * PowerSeries.subst ((2⁻¹ : ℚ) • ((MvPowerSeries.X 0 : Q3) ^ 2 * z))
        (PowerSeries.exp ℚ)) =
      if 2 ∣ m then
        (1 / (2 ^ (m / 2) * (m / 2).factorial : ℚ)) *
          MvPowerSeries.coeff (idx 0 p n) (h * z ^ (m / 2))
      else 0 := by
  let u : Q3 := (2⁻¹ : ℚ) • ((MvPowerSeries.X 0 : Q3) ^ 2 * z)
  have hu0 : MvPowerSeries.constantCoeff u = 0 := by simp [u]
  have hsub : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero hu0
  have hsubst : ∀ e : Fin 3 →₀ ℕ,
      MvPowerSeries.coeff e (PowerSeries.subst u (PowerSeries.exp ℚ)) =
      if 2 ∣ e 0 then
        (1 / (2 ^ (e 0 / 2) * (e 0 / 2).factorial : ℚ)) *
          MvPowerSeries.coeff (idx 0 (e 1) (e 2)) (z ^ (e 0 / 2))
      else 0 := by
    intro e
    rw [PowerSeries.coeff_subst hsub]
    have hterm : ∀ d : ℕ,
        PowerSeries.coeff d (PowerSeries.exp ℚ) • MvPowerSeries.coeff e (u ^ d) =
        if e 0 = 2 * d then
          (1 / (2 ^ d * d.factorial : ℚ)) * MvPowerSeries.coeff (idx 0 (e 1) (e 2)) (z ^ d)
        else 0 := by
      intro d
      rw [PowerSeries.coeff_exp, smul_eq_mul]
      have hud : u ^ d = ((2⁻¹ : ℚ) ^ d) • (z ^ d * (MvPowerSeries.X 0 : Q3) ^ (2 * d)) := by
        dsimp only [u]
        rw [smul_pow, mul_pow, ← pow_mul, mul_comm (z ^ d)]
      rw [hud, map_smul, smul_eq_mul,
        show MvPowerSeries.coeff e (z ^ d * (MvPowerSeries.X 0 : Q3) ^ (2 * d)) =
          MvPowerSeries.coeff (idx (e 0) (e 1) (e 2))
            (z ^ d * (MvPowerSeries.X 0 : Q3) ^ (2 * d)) by rw [← finsupp_eq_idx e],
        coeff_mul_X0_pow (indepT_pow hz d)]
      split_ifs with h0
      · simp only [Algebra.algebraMap_self, RingHom.id_apply]
        have h2 : (2⁻¹ : ℚ) ^ d = (2 ^ d : ℚ)⁻¹ := inv_pow 2 d
        rw [h2]; ring
      · ring
    simp_rw [hterm]
    by_cases hdiv : 2 ∣ e 0
    · rw [ite_eq_left hdiv, finsum_eq_single _ (e 0 / 2)]
      · obtain ⟨k, hk⟩ := hdiv
        rw [ite_eq_left (by omega)]
      · intro d hd
        obtain ⟨k, hk⟩ := hdiv
        rw [ite_eq_right (by omega)]
    · rw [ite_eq_right hdiv]
      apply finsum_eq_zero_of_forall_eq_zero
      intro d
      rw [ite_eq_right (fun h => hdiv ⟨d, h⟩)]
  rw [MvPowerSeries.coeff_mul]
  by_cases hdiv : 2 ∣ m
  · rw [ite_eq_left hdiv, MvPowerSeries.coeff_mul, mul_sum]
    have hfilt : ∑ x ∈ antidiagonal (idx m p n),
          MvPowerSeries.coeff x.1 h *
            MvPowerSeries.coeff x.2 (PowerSeries.subst u (PowerSeries.exp ℚ)) =
        ∑ x ∈ (antidiagonal (idx m p n)).filter (fun x => x.1 0 = 0),
          MvPowerSeries.coeff x.1 h *
            MvPowerSeries.coeff x.2 (PowerSeries.subst u (PowerSeries.exp ℚ)) := by
      rw [sum_filter]
      apply sum_congr rfl; intro x _
      split_ifs with h0
      · rfl
      · rw [hh x.1 h0, zero_mul]
    rw [hfilt]
    apply sum_nbij'
      (fun x : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ) => (x.1, idx 0 (x.2 1) (x.2 2)))
      (fun x : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ) => (x.1, idx m (x.2 1) (x.2 2)))
    · intro x hx
      obtain ⟨hmem, h10⟩ := mem_filter.mp hx
      rw [Finset.mem_antidiagonal] at hmem ⊢
      have h1 := congrArg (fun g : Fin 3 →₀ ℕ => g 1) hmem
      have h2 := congrArg (fun g : Fin 3 →₀ ℕ => g 2) hmem
      simp only [Finsupp.add_apply, idx_apply_one, idx_apply_two] at h1 h2
      ext i; fin_cases i
      · simp [h10, idx_apply_zero]
      · simp [idx_apply_one, h1]
      · simp [idx_apply_two, h2]
    · intro x hx
      rw [Finset.mem_antidiagonal] at hx
      have h0 := congrArg (fun g : Fin 3 →₀ ℕ => g 0) hx
      have h1 := congrArg (fun g : Fin 3 →₀ ℕ => g 1) hx
      have h2 := congrArg (fun g : Fin 3 →₀ ℕ => g 2) hx
      simp only [Finsupp.add_apply, idx_apply_zero, idx_apply_one, idx_apply_two] at h0 h1 h2
      refine mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, by dsimp; omega⟩
      ext i; fin_cases i
      · simp [idx_apply_zero]; omega
      · simp [idx_apply_one, h1]
      · simp [idx_apply_two, h2]
    · intro x hx
      obtain ⟨hmem, h10⟩ := mem_filter.mp hx
      rw [Finset.mem_antidiagonal] at hmem
      have h0 := congrArg (fun g : Fin 3 →₀ ℕ => g 0) hmem
      simp only [Finsupp.add_apply, idx_apply_zero] at h0
      refine Prod.ext rfl ?_
      ext i; fin_cases i
      · simp [idx]; omega
      · simp [idx]
      · simp [idx]
    · intro x hx
      rw [Finset.mem_antidiagonal] at hx
      have h0 := congrArg (fun g : Fin 3 →₀ ℕ => g 0) hx
      simp only [Finsupp.add_apply, idx_apply_zero] at h0
      refine Prod.ext rfl ?_
      ext i; fin_cases i
      · simp [idx]; omega
      · simp [idx]
      · simp [idx]
    · intro x hx
      obtain ⟨hmem, h10⟩ := mem_filter.mp hx
      rw [Finset.mem_antidiagonal] at hmem
      have h0 := congrArg (fun g : Fin 3 →₀ ℕ => g 0) hmem
      simp only [Finsupp.add_apply, idx_apply_zero] at h0
      have hx20 : x.2 0 = m := by omega
      rw [hsubst x.2, hx20, ite_eq_left hdiv]
      ring
  · rw [ite_eq_right hdiv]
    apply sum_eq_zero
    intro x hx
    have hmem := Finset.mem_antidiagonal.mp hx
    by_cases h10 : x.1 0 = 0
    · have h0 := congrArg (fun g : Fin 3 →₀ ℕ => g 0) hmem
      simp only [Finsupp.add_apply, idx_apply_zero] at h0
      have hx20 : x.2 0 = m := by omega
      rw [hsubst x.2, hx20, ite_eq_right hdiv, mul_zero]
    · rw [hh x.1 h10, zero_mul]

/-- Relate `G` (Theorem 1, variables `s, w, y`) to `G1` (variables `t = s*y, w, Y = y^2`). -/
private theorem coeff_G_eq_coeff_G1 (k p n : ℕ) (hkn : k ≤ n) :
    let t : Q3 := MvPowerSeries.X 0
    let w : Q3 := MvPowerSeries.X 1
    let y : Q3 := MvPowerSeries.X 2
    let G : Q3 :=
      ((1 - y ^ 2 * (1 - t * y + y ^ 2)⁻¹) ^ 2)⁻¹ * ((1 - w * t * y + w ^ 2 * y ^ 2)⁻¹ - 1)
    let G1 : Q3 :=
      (1 + 2 * y * (1 - t)⁻¹ + y ^ 2 * ((1 - t) ^ 2)⁻¹) * ((1 - w * t + w ^ 2 * y)⁻¹ - 1)
    MvPowerSeries.coeff (idx (2 * k) p (2 * n)) G =
      MvPowerSeries.coeff (idx (2 * k) p (n - k)) G1 := by
  intro t w y G G1
  -- Compute `coeff (idx a p q) G1` directly, mirroring `coeff_G`!
  let Q1 : Q3 := (1 - w * t + w ^ 2 * y)⁻¹ - 1
  have hQ1 : ∀ e : Fin 3 →₀ ℕ, MvPowerSeries.coeff e Q1 =
      if 1 ≤ e 1 ∧ e 0 + 2 * e 2 = e 1 then
        (-1 : ℚ) ^ (e 2) * (Nat.choose (e 1 - e 2) (e 2) : ℚ)
      else 0 := by
    intro e
    let u : Q3 := w * t - w ^ 2 * y
    have hu0 : MvPowerSeries.constantCoeff u = 0 := by simp [u, t, w, y]
    have hsub : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero hu0
    have heq : 1 - w * t + w ^ 2 * y = 1 - u := by simp only [u]; ring
    dsimp only [Q1]
    rw [heq, inv_one_sub_eq_subst u hu0, map_sub, PowerSeries.coeff_subst hsub]
    have hcoeff_ud : ∀ d : ℕ, MvPowerSeries.coeff e (u ^ d) =
        if e 0 + e 2 = d ∧ e 0 + 2 * e 2 = e 1 then
          (-1 : ℚ) ^ (e 2) * (Nat.choose d (e 2) : ℚ)
        else 0 := by
      intro d
      have hud : u ^ d = ∑ b ∈ range (d + 1),
          ((-1 : ℚ) ^ b * (Nat.choose d b : ℚ)) • (t ^ (d - b) * w ^ (d + b) * y ^ b) := by
        have hfac : u = w * (-(w * y) + t) := by simp only [u]; ring
        rw [hfac, mul_pow, add_pow, mul_sum]
        apply sum_congr rfl
        intro b hb
        have h1 : (-(w * y)) ^ b = (-1 : ℚ) ^ b • (w ^ b * y ^ b) := by
          rw [neg_eq_neg_one_mul, mul_pow, mul_pow]
          simp [Algebra.smul_def]
        rw [h1]
        rw [show (Nat.choose d b : Q3) = (Nat.choose d b : ℚ) • (1 : Q3) by
          simp [Algebra.smul_def]]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_one]
        congr 1
        · ring
        · rw [pow_add]; ring
      rw [hud, map_sum]
      dsimp only [t, w, y]
      simp_rw [map_smul, smul_eq_mul, coeff_X_pow_mul]
      by_cases hc : e 0 + e 2 = d ∧ e 0 + 2 * e 2 = e 1
      · rw [ite_eq_left hc, sum_eq_single (e 2)]
        · have hidx : e = idx (d - e 2) (d + e 2) (e 2) := by
            ext i; fin_cases i <;> simp [idx] <;> omega
          rw [ite_eq_left hidx, mul_one]
        · intro b _ hne
          have hne_idx : e ≠ idx (d - b) (d + b) b := fun h => hne (by
            have := congrArg (fun f => f 2) h; rw [idx_apply_two] at this; omega)
          rw [ite_eq_right hne_idx, mul_zero]
        · intro h; exact False.elim (h (mem_range.mpr (by omega)))
      · rw [ite_eq_right hc]
        apply sum_eq_zero; intro b hb
        have hbd : b ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hb)
        have hne_idx : e ≠ idx (d - b) (d + b) b := fun h => by
          have h0 : e 0 = d - b := by simpa [idx_apply_zero] using congrArg (fun f => f 0) h
          have h1 : e 1 = d + b := by simpa [idx_apply_one] using congrArg (fun f => f 1) h
          have h2 : e 2 = b := by simpa [idx_apply_two] using congrArg (fun f => f 2) h
          exact hc ⟨by omega, by omega⟩
        rw [ite_eq_right hne_idx, mul_zero]
    simp_rw [PowerSeries.coeff_mk, one_smul, hcoeff_ud]
    by_cases h1 : 1 ≤ e 1 ∧ e 0 + 2 * e 2 = e 1
    · rw [ite_eq_left h1]
      have he0 : e ≠ 0 := fun h => by
        have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h; simp at this; omega
      rw [MvPowerSeries.coeff_one, ite_eq_right he0, sub_zero, finsum_eq_single _ (e 0 + e 2)]
      · rw [ite_eq_left ⟨rfl, h1.2⟩, show e 0 + e 2 = e 1 - e 2 by omega]
      · intro d hd; rw [ite_eq_right (fun h => hd h.1.symm)]
    · rw [ite_eq_right h1]
      by_cases he0 : e = 0
      · subst he0
        rw [MvPowerSeries.coeff_one, ite_eq_left rfl, finsum_eq_single _ 0]
        · simp
        · intro d hd; rw [ite_eq_right (by simp; omega)]
      · rw [MvPowerSeries.coeff_one, ite_eq_right he0, sub_zero]
        apply finsum_eq_zero_of_forall_eq_zero; intro d
        split_ifs with hc
        · exfalso; apply h1
          have : 1 ≤ e 1 := by
            by_contra h0
            exact he0 (by rw [finsupp_eq_idx e, idx_eq_zero_iff]; omega)
          exact ⟨this, hc.2⟩
        · rfl
  have hinv1 : ∀ e : Fin 3 →₀ ℕ, MvPowerSeries.coeff e ((1 - t)⁻¹) =
      if e 1 = 0 ∧ e 2 = 0 then 1 else 0 := by
    intro e
    have hu0 : MvPowerSeries.constantCoeff t = 0 := by simp [t]
    have hsub : PowerSeries.HasSubst t := PowerSeries.HasSubst.of_constantCoeff_zero hu0
    rw [inv_one_sub_eq_subst t hu0, PowerSeries.coeff_subst hsub]
    have hpow : ∀ d : ℕ, MvPowerSeries.coeff e (t ^ d) = if e = idx d 0 0 then 1 else 0 := by
      intro d
      simpa [t] using coeff_X_pow_mul d 0 0 e
    simp_rw [PowerSeries.coeff_mk, one_smul, hpow]
    by_cases hc : e 1 = 0 ∧ e 2 = 0
    · rw [ite_eq_left hc, finsum_eq_single _ (e 0)]
      · have heq : e = idx (e 0) 0 0 := by ext i; fin_cases i <;> simp [idx, hc.1, hc.2]
        rw [ite_eq_left heq]
      · intro d hd
        have hne : e ≠ idx d 0 0 := fun h => hd (by
          have := congrArg (fun f => f 0) h; rw [idx_apply_zero] at this; omega)
        rw [ite_eq_right hne]
    · rw [ite_eq_right hc]
      apply finsum_eq_zero_of_forall_eq_zero; intro d
      have hne : e ≠ idx d 0 0 := fun h => hc ⟨by
        simpa [idx_apply_one] using congrArg (fun f => f 1) h, by
        simpa [idx_apply_two] using congrArg (fun f => f 2) h⟩
      rw [ite_eq_right hne]
  have hinv2 : ∀ e : Fin 3 →₀ ℕ, MvPowerSeries.coeff e (((1 - t) ^ 2)⁻¹) =
      if e 1 = 0 ∧ e 2 = 0 then ((e 0 + 1 : ℕ) : ℚ) else 0 := by
    intro e
    have hu0 : MvPowerSeries.constantCoeff t = 0 := by simp [t]
    have hsub : PowerSeries.HasSubst t := PowerSeries.HasSubst.of_constantCoeff_zero hu0
    rw [inv_one_sub_sq_eq_subst t hu0, PowerSeries.coeff_subst hsub]
    have hpow : ∀ d : ℕ, MvPowerSeries.coeff e (t ^ d) = if e = idx d 0 0 then 1 else 0 := by
      intro d; simpa [t] using coeff_X_pow_mul d 0 0 e
    simp_rw [PowerSeries.coeff_mk, smul_eq_mul, hpow]
    by_cases hc : e 1 = 0 ∧ e 2 = 0
    · rw [ite_eq_left hc, finsum_eq_single _ (e 0)]
      · have heq : e = idx (e 0) 0 0 := by ext i; fin_cases i <;> simp [idx, hc.1, hc.2]
        rw [ite_eq_left heq, mul_one]
      · intro d hd
        have hne : e ≠ idx d 0 0 := fun h => hd (by
          have := congrArg (fun f => f 0) h; rw [idx_apply_zero] at this; omega)
        rw [ite_eq_right hne, mul_zero]
    · rw [ite_eq_right hc]
      apply finsum_eq_zero_of_forall_eq_zero; intro d
      have hne : e ≠ idx d 0 0 := fun h => hc ⟨by
        simpa [idx_apply_one] using congrArg (fun f => f 1) h, by
        simpa [idx_apply_two] using congrArg (fun f => f 2) h⟩
      rw [ite_eq_right hne, mul_zero]
  have hmul1 : ∀ q : ℕ, MvPowerSeries.coeff (idx (2 * k) p q) ((1 - t)⁻¹ * Q1) =
      if 1 ≤ p ∧ 2 * q ≤ p ∧ p ≤ 2 * k + 2 * q then
        (-1 : ℚ) ^ q * (Nat.choose (p - q) q : ℚ)
      else 0 := by
    intro q
    rw [MvPowerSeries.coeff_mul]
    by_cases hc : 1 ≤ p ∧ 2 * q ≤ p ∧ p ≤ 2 * k + 2 * q
    · rw [ite_eq_left hc]
      let u1 := idx (2 * k + 2 * q - p) 0 0
      let u2 := idx (p - 2 * q) p q
      have hsum : u1 + u2 = idx (2 * k) p q := by rw [idx_add]; congr 1 <;> omega
      rw [sum_eq_single (u1, u2)]
      · rw [hinv1, hQ1]
        simp only [u1, u2, idx_apply_zero, idx_apply_one, idx_apply_two]
        rw [ite_eq_left ⟨trivial, trivial⟩, ite_eq_left ⟨hc.1, by omega⟩, one_mul]
      · intro x hx hne
        have hmem := Finset.mem_antidiagonal.mp hx
        rw [hinv1, hQ1]
        split_ifs with h1 h2
        · exfalso; apply hne
          have hx0 := congrArg (fun g : Fin 3 →₀ ℕ => g 0) hmem
          have hx1 := congrArg (fun g : Fin 3 →₀ ℕ => g 1) hmem
          have hx2 := congrArg (fun g : Fin 3 →₀ ℕ => g 2) hmem
          simp only [Finsupp.add_apply, idx_apply_zero, idx_apply_one, idx_apply_two] at hx0 hx1 hx2
          refine Prod.ext ?_ ?_
          · rw [finsupp_eq_idx x.1]; dsimp [u1]; congr 1 <;> omega
          · rw [finsupp_eq_idx x.2]; dsimp [u2]; congr 1 <;> omega
        · ring
        · ring
        · ring
      · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr hsum))
    · rw [ite_eq_right hc]
      apply sum_eq_zero; intro x hx
      have hmem := Finset.mem_antidiagonal.mp hx
      rw [hinv1, hQ1]
      split_ifs with h1 h2
      · exfalso; apply hc
        have hx0 := congrArg (fun g : Fin 3 →₀ ℕ => g 0) hmem
        have hx1 := congrArg (fun g : Fin 3 →₀ ℕ => g 1) hmem
        have hx2 := congrArg (fun g : Fin 3 →₀ ℕ => g 2) hmem
        simp only [Finsupp.add_apply, idx_apply_zero, idx_apply_one, idx_apply_two] at hx0 hx1 hx2
        omega
      · ring
      · ring
      · ring
  have hmul2 : ∀ q : ℕ, MvPowerSeries.coeff (idx (2 * k) p q) (((1 - t) ^ 2)⁻¹ * Q1) =
      if 1 ≤ p ∧ 2 * q ≤ p ∧ p ≤ 2 * k + 2 * q then
        ((2 * k + 2 * q - p + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ q * (Nat.choose (p - q) q : ℚ))
      else 0 := by
    intro q
    rw [MvPowerSeries.coeff_mul]
    by_cases hc : 1 ≤ p ∧ 2 * q ≤ p ∧ p ≤ 2 * k + 2 * q
    · rw [ite_eq_left hc]
      let u1 := idx (2 * k + 2 * q - p) 0 0
      let u2 := idx (p - 2 * q) p q
      have hsum : u1 + u2 = idx (2 * k) p q := by rw [idx_add]; congr 1 <;> omega
      rw [sum_eq_single (u1, u2)]
      · rw [hinv2, hQ1]
        simp only [u1, u2, idx_apply_zero, idx_apply_one, idx_apply_two]
        rw [ite_eq_left ⟨trivial, trivial⟩, ite_eq_left ⟨hc.1, by omega⟩]
      · intro x hx hne
        have hmem := Finset.mem_antidiagonal.mp hx
        rw [hinv2, hQ1]
        split_ifs with h1 h2
        · exfalso; apply hne
          have hx0 := congrArg (fun g : Fin 3 →₀ ℕ => g 0) hmem
          have hx1 := congrArg (fun g : Fin 3 →₀ ℕ => g 1) hmem
          have hx2 := congrArg (fun g : Fin 3 →₀ ℕ => g 2) hmem
          simp only [Finsupp.add_apply, idx_apply_zero, idx_apply_one, idx_apply_two] at hx0 hx1 hx2
          refine Prod.ext ?_ ?_
          · rw [finsupp_eq_idx x.1]; dsimp [u1]; congr 1 <;> omega
          · rw [finsupp_eq_idx x.2]; dsimp [u2]; congr 1 <;> omega
        · ring
        · ring
        · ring
      · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr hsum))
    · rw [ite_eq_right hc]
      apply sum_eq_zero; intro x hx
      have hmem := Finset.mem_antidiagonal.mp hx
      rw [hinv2, hQ1]
      split_ifs with h1 h2
      · exfalso; apply hc
        have hx0 := congrArg (fun g : Fin 3 →₀ ℕ => g 0) hmem
        have hx1 := congrArg (fun g : Fin 3 →₀ ℕ => g 1) hmem
        have hx2 := congrArg (fun g : Fin 3 →₀ ℕ => g 2) hmem
        simp only [Finsupp.add_apply, idx_apply_zero, idx_apply_one, idx_apply_two] at hx0 hx1 hx2
        omega
      · ring
      · ring
      · ring
  have hG1 : G1 = Q1 + (2 : ℚ) • (y ^ 1 * ((1 - t)⁻¹ * Q1)) +
      y ^ 2 * (((1 - t) ^ 2)⁻¹ * Q1) := by
    dsimp only [G1, Q1]
    simp only [pow_one, Algebra.smul_def, map_ofNat]
    ring
  rw [coeff_G, hG1, map_add, map_add, map_smul, smul_eq_mul, coeff_y_pow_mul 1, coeff_y_pow_mul 2]
  simp only [idx_apply_zero, idx_apply_one, idx_apply_two]
  rw [hQ1, hmul1 (n - k - 1), hmul2 (n - k - 2)]
  simp only [idx_apply_zero, idx_apply_one, idx_apply_two]
  by_cases hmain : 1 ≤ p ∧ p ≤ 2 * n
  · rw [ite_eq_left ⟨hmain.1, hmain.2, by omega, ⟨n - k, by omega⟩⟩]
    congr 1
    · congr 1
      · by_cases hpeq : 2 * n = p
        · rw [ite_eq_left hpeq, ite_eq_left ⟨hmain.1, by omega⟩]
          have : (p - 2 * k) / 2 = n - k := by omega
          rw [this]
        · rw [ite_eq_right hpeq, ite_eq_right (by omega)]
      · by_cases h1 : p + 2 ≤ 2 * n ∧ 2 * n - 2 - p ≤ 2 * k ∧ 2 * k ≤ 2 * n - 2
        · rw [ite_eq_left h1, ite_eq_left (by omega : 1 ≤ n - k),
            ite_eq_left ⟨hmain.1, by omega, by omega⟩]
          have : (2 * n - 2 - 2 * k) / 2 = n - k - 1 := by omega
          rw [this]
        · rw [ite_eq_right h1]
          split_ifs with ha hb
          · exfalso; exact h1 ⟨by omega, by omega, by omega⟩
          · ring
          · ring
    · by_cases h2 : p + 4 ≤ 2 * n ∧ 2 * n - 4 - p ≤ 2 * k ∧ 2 * k ≤ 2 * n - 4
      · rw [ite_eq_left h2, ite_eq_left (by omega : 2 ≤ n - k),
          ite_eq_left ⟨hmain.1, by omega, by omega⟩]
        have hdiv : (2 * n - 4 - 2 * k) / 2 = n - k - 2 := by omega
        have hlin : 2 * k + 2 * (n - k - 2) - p + 1 = 2 * n - 3 - p := by omega
        rw [hdiv, hlin]
      · rw [ite_eq_right h2]
        split_ifs with ha hb
        · exfalso; exact h2 ⟨by omega, by omega, by omega⟩
        · rfl
        · rfl
  · rw [ite_eq_right (fun h => hmain ⟨h.1, h.2.1⟩)]
    have hz0 : ¬(1 ≤ p ∧ 2 * k + 2 * (n - k) = p) := fun h => hmain ⟨h.1, by omega⟩
    have hz1 : (if 1 ≤ n - k then
        if 1 ≤ p ∧ 2 * (n - k - 1) ≤ p ∧ p ≤ 2 * k + 2 * (n - k - 1) then
          (-1 : ℚ) ^ (n - k - 1) * (Nat.choose (p - (n - k - 1)) (n - k - 1) : ℚ)
        else 0
      else 0) = 0 := by
      split_ifs with ha hb
      · exact False.elim (hmain ⟨hb.1, by omega⟩)
      · rfl
      · rfl
    have hz2 : (if 2 ≤ n - k then
        if 1 ≤ p ∧ 2 * (n - k - 2) ≤ p ∧ p ≤ 2 * k + 2 * (n - k - 2) then
          ((2 * k + 2 * (n - k - 2) - p + 1 : ℕ) : ℚ) *
            ((-1 : ℚ) ^ (n - k - 2) * (Nat.choose (p - (n - k - 2)) (n - k - 2) : ℚ))
        else 0
      else 0) = 0 := by
      split_ifs with ha hb
      · exact False.elim (hmain ⟨hb.1, by omega⟩)
      · rfl
      · rfl
    rw [ite_eq_right hz0, hz1, hz2]
    ring

/-- Exact partial-fraction identity for `G1 + 1`. -/
private theorem G1_add_one_eq_partial_fraction :
    let t : Q3 := MvPowerSeries.X 0
    let w : Q3 := MvPowerSeries.X 1
    let y : Q3 := MvPowerSeries.X 2
    let D0 : Q3 := 1 - w * (1 - w * y)
    let G1 : Q3 :=
      (1 + 2 * y * (1 - t)⁻¹ + y ^ 2 * ((1 - t) ^ 2)⁻¹) * ((1 - w * t + w ^ 2 * y)⁻¹ - 1)
    let A2 : Q3 := (1 - w) ^ 2 * (1 - w * y) ^ 2 * ((1 + w ^ 2 * y) * D0 ^ 2)⁻¹
    let B2 : Q3 := (2 - w * (y + 2) * (1 + y * (1 - w * (2 - w * y)))) * (D0 ^ 2)⁻¹ * (w * y)
    let C2 : Q3 := (1 - w * y) * D0⁻¹ * (w * y ^ 2)
    let r : Q3 := w * (1 + w ^ 2 * y)⁻¹
    G1 + 1 = A2 * (1 - r * t)⁻¹ + (B2 - C2) * (1 - t)⁻¹ + C2 * ((1 - t) ^ 2)⁻¹ := by
  intro t w y D0 G1 A2 B2 C2 r
  have hc_t : MvPowerSeries.constantCoeff (1 - t) = 1 := by simp [t]
  have hc_t2 : MvPowerSeries.constantCoeff ((1 - t) ^ 2) = 1 := by simp [t]
  have hc_q : MvPowerSeries.constantCoeff (1 - w * t + w ^ 2 * y) = 1 := by simp [t, w, y]
  have hc_D : MvPowerSeries.constantCoeff D0 = 1 := by simp [D0, w, y]
  have hc_D2 : MvPowerSeries.constantCoeff (D0 ^ 2) = 1 := by simp [D0, w, y]
  have hc_p : MvPowerSeries.constantCoeff (1 + w ^ 2 * y) = 1 := by simp [w, y]
  have hc_pD2 : MvPowerSeries.constantCoeff ((1 + w ^ 2 * y) * D0 ^ 2) = 1 := by simp [D0, w, y]
  have hc_rt : MvPowerSeries.constantCoeff (1 - r * t) = 1 := by simp [r, t]
  -- Multiply both sides by the unit `U = (1 - t)^2 * (1 - w*t + w^2*y) * (1 + w^2*y) * D0^2`.
  let U : Q3 := (1 - t) ^ 2 * (1 - w * t + w ^ 2 * y) * (1 + w ^ 2 * y) * D0 ^ 2
  have hc_U : MvPowerSeries.constantCoeff U = 1 := by simp [U, D0, t, w, y]
  have hcancel : ∀ X Y : Q3, U * X = U * Y → X = Y := fun X Y h => by
    calc X = 1 * X := (one_mul X).symm
      _ = (U⁻¹ * U) * X := by rw [inv_mul_cancel_of_constantCoeff_one U hc_U]
      _ = U⁻¹ * (U * X) := mul_assoc _ _ _
      _ = U⁻¹ * (U * Y) := by rw [h]
      _ = (U⁻¹ * U) * Y := (mul_assoc _ _ _).symm
      _ = Y := by rw [inv_mul_cancel_of_constantCoeff_one U hc_U, one_mul]
  apply hcancel
  -- Helper simplifications of `U * inv`.
  have h_t1 : (1 - t) ^ 2 * (1 - t)⁻¹ = 1 - t := by
    calc (1 - t) ^ 2 * (1 - t)⁻¹ = (1 - t) * ((1 - t) * (1 - t)⁻¹) := by ring
      _ = 1 - t := by rw [mul_inv_cancel_of_constantCoeff_one _ hc_t, mul_one]
  have h_t2 : (1 - t) ^ 2 * ((1 - t) ^ 2)⁻¹ = 1 := mul_inv_cancel_of_constantCoeff_one _ hc_t2
  have h_q : (1 - w * t + w ^ 2 * y) * (1 - w * t + w ^ 2 * y)⁻¹ = 1 :=
    mul_inv_cancel_of_constantCoeff_one _ hc_q
  have h_D : D0 ^ 2 * D0⁻¹ = D0 := by
    calc D0 ^ 2 * D0⁻¹ = D0 * (D0 * D0⁻¹) := by ring
      _ = D0 := by rw [mul_inv_cancel_of_constantCoeff_one _ hc_D, mul_one]
  have h_D2 : D0 ^ 2 * (D0 ^ 2)⁻¹ = 1 := mul_inv_cancel_of_constantCoeff_one _ hc_D2
  have h_pD2 : ((1 + w ^ 2 * y) * D0 ^ 2) * ((1 + w ^ 2 * y) * D0 ^ 2)⁻¹ = 1 :=
    mul_inv_cancel_of_constantCoeff_one _ hc_pD2
  have h_rt : (1 - w * t + w ^ 2 * y) * (1 - r * t)⁻¹ = 1 + w ^ 2 * y := by
    have hfac : (1 + w ^ 2 * y) * (1 - r * t) = 1 - w * t + w ^ 2 * y := by
      dsimp only [r]
      calc (1 + w ^ 2 * y) * (1 - w * (1 + w ^ 2 * y)⁻¹ * t)
          = (1 + w ^ 2 * y) - w * t * ((1 + w ^ 2 * y) * (1 + w ^ 2 * y)⁻¹) := by ring
        _ = (1 + w ^ 2 * y) - w * t * 1 := by
            rw [mul_inv_cancel_of_constantCoeff_one _ hc_p]
        _ = 1 - w * t + w ^ 2 * y := by ring
    rw [← hfac, mul_assoc, mul_inv_cancel_of_constantCoeff_one _ hc_rt, mul_one]
  have hLHS : U * (G1 + 1) =
      ((1 - t) ^ 2 + 2 * y * (1 - t) + y ^ 2) *
        (1 - (1 - w * t + w ^ 2 * y)) * (1 + w ^ 2 * y) * D0 ^ 2 +
      (1 - t) ^ 2 * (1 - w * t + w ^ 2 * y) * (1 + w ^ 2 * y) * D0 ^ 2 := by
    dsimp only [U, G1]
    have h1 : (1 - t) ^ 2 * (1 + 2 * y * (1 - t)⁻¹ + y ^ 2 * ((1 - t) ^ 2)⁻¹) =
        (1 - t) ^ 2 + 2 * y * (1 - t) + y ^ 2 := by
      calc (1 - t) ^ 2 * (1 + 2 * y * (1 - t)⁻¹ + y ^ 2 * ((1 - t) ^ 2)⁻¹)
          = (1 - t) ^ 2 + 2 * y * ((1 - t) ^ 2 * (1 - t)⁻¹) +
            y ^ 2 * ((1 - t) ^ 2 * ((1 - t) ^ 2)⁻¹) := by ring
        _ = (1 - t) ^ 2 + 2 * y * (1 - t) + y ^ 2 := by rw [h_t1, h_t2]; ring
    have h2 : (1 - w * t + w ^ 2 * y) * ((1 - w * t + w ^ 2 * y)⁻¹ - 1) =
        1 - (1 - w * t + w ^ 2 * y) := by
      rw [mul_sub, h_q, mul_one]
    calc (1 - t) ^ 2 * (1 - w * t + w ^ 2 * y) * (1 + w ^ 2 * y) * D0 ^ 2 *
          ((1 + 2 * y * (1 - t)⁻¹ + y ^ 2 * ((1 - t) ^ 2)⁻¹) *
            ((1 - w * t + w ^ 2 * y)⁻¹ - 1) + 1)
        = ((1 - t) ^ 2 * (1 + 2 * y * (1 - t)⁻¹ + y ^ 2 * ((1 - t) ^ 2)⁻¹)) *
            ((1 - w * t + w ^ 2 * y) * ((1 - w * t + w ^ 2 * y)⁻¹ - 1)) *
            (1 + w ^ 2 * y) * D0 ^ 2 +
          (1 - t) ^ 2 * (1 - w * t + w ^ 2 * y) * (1 + w ^ 2 * y) * D0 ^ 2 := by ring
      _ = _ := by rw [h1, h2]
  have hRHS : U * (A2 * (1 - r * t)⁻¹ + (B2 - C2) * (1 - t)⁻¹ + C2 * ((1 - t) ^ 2)⁻¹) =
      (1 - t) ^ 2 * (1 - w) ^ 2 * (1 - w * y) ^ 2 * (1 + w ^ 2 * y) +
      (1 - t) * (1 - w * t + w ^ 2 * y) * (1 + w ^ 2 * y) *
        ((2 - w * (y + 2) * (1 + y * (1 - w * (2 - w * y)))) * (w * y) -
          (1 - w * y) * D0 * (w * y ^ 2)) +
      (1 - w * t + w ^ 2 * y) * (1 + w ^ 2 * y) * ((1 - w * y) * D0 * (w * y ^ 2)) := by
    dsimp only [U, A2, B2, C2]
    have hA : (1 - t) ^ 2 * (1 - w * t + w ^ 2 * y) * (1 + w ^ 2 * y) * D0 ^ 2 *
        ((1 - w) ^ 2 * (1 - w * y) ^ 2 * ((1 + w ^ 2 * y) * D0 ^ 2)⁻¹ * (1 - r * t)⁻¹) =
        (1 - t) ^ 2 * (1 - w) ^ 2 * (1 - w * y) ^ 2 * (1 + w ^ 2 * y) := by
      calc _ = (1 - t) ^ 2 * (1 - w) ^ 2 * (1 - w * y) ^ 2 *
            (((1 + w ^ 2 * y) * D0 ^ 2) * ((1 + w ^ 2 * y) * D0 ^ 2)⁻¹) *
            ((1 - w * t + w ^ 2 * y) * (1 - r * t)⁻¹) := by ring
        _ = _ := by rw [h_pD2, h_rt]; ring
    have hB : (1 - t) ^ 2 * (1 - w * t + w ^ 2 * y) * (1 + w ^ 2 * y) * D0 ^ 2 *
        (((2 - w * (y + 2) * (1 + y * (1 - w * (2 - w * y)))) * (D0 ^ 2)⁻¹ * (w * y) -
          (1 - w * y) * D0⁻¹ * (w * y ^ 2)) * (1 - t)⁻¹) =
        (1 - t) * (1 - w * t + w ^ 2 * y) * (1 + w ^ 2 * y) *
          ((2 - w * (y + 2) * (1 + y * (1 - w * (2 - w * y)))) * (w * y) -
            (1 - w * y) * D0 * (w * y ^ 2)) := by
      calc _ = ((1 - t) ^ 2 * (1 - t)⁻¹) * (1 - w * t + w ^ 2 * y) * (1 + w ^ 2 * y) *
            ((2 - w * (y + 2) * (1 + y * (1 - w * (2 - w * y)))) * (D0 ^ 2 * (D0 ^ 2)⁻¹) *
              (w * y) - (1 - w * y) * (D0 ^ 2 * D0⁻¹) * (w * y ^ 2)) := by ring
        _ = _ := by rw [h_t1, h_D2, h_D]; ring
    have hC : (1 - t) ^ 2 * (1 - w * t + w ^ 2 * y) * (1 + w ^ 2 * y) * D0 ^ 2 *
        ((1 - w * y) * D0⁻¹ * (w * y ^ 2) * ((1 - t) ^ 2)⁻¹) =
        (1 - w * t + w ^ 2 * y) * (1 + w ^ 2 * y) * ((1 - w * y) * D0 * (w * y ^ 2)) := by
      calc _ = ((1 - t) ^ 2 * ((1 - t) ^ 2)⁻¹) * (1 - w * t + w ^ 2 * y) * (1 + w ^ 2 * y) *
            ((1 - w * y) * (D0 ^ 2 * D0⁻¹) * (w * y ^ 2)) := by ring
        _ = _ := by rw [h_t2, h_D]; ring
    rw [mul_add, mul_add, hA, hB, hC]
  rw [hLHS, hRHS]
  dsimp only [D0]
  ring

/-! ### Part 4: Asymptotic density helpers for Theorem 6 -/

private noncomputable def DR (k : ℕ) : ℝ :=
  ((2 * k).factorial : ℝ) / (2 ^ k * k.factorial)

private theorem DR_eq_cast_D (k : ℕ) : DR k = (D k : ℝ) := by
  simp [DR, D]

private theorem DR_pos (k : ℕ) : 0 < DR k := by
  unfold DR; positivity

private theorem DR_succ (k : ℕ) : DR (k + 1) = (2 * k + 1 : ℝ) * DR k := by
  rw [DR_eq_cast_D, DR_eq_cast_D, D_succ]
  push_cast; ring

private theorem DR_eq_prod_mul (m b : ℕ) (hb : b ≤ m) :
    DR m = (∏ j ∈ range b, (2 * ((m - b + j : ℕ) : ℝ) + 1)) * DR (m - b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hbm : b ≤ m := by omega
    rw [ih hbm]
    have hsub : m - b = (m - (b + 1)) + 1 := by omega
    rw [hsub, DR_succ, ← mul_assoc]
    congr 1
    rw [prod_range_succ']
    have h0 : 2 * ((m - (b + 1) + 0 : ℕ) : ℝ) + 1 = 2 * ((m - (b + 1) : ℕ) : ℝ) + 1 := by simp
    rw [h0]
    congr 1
    apply prod_congr rfl
    intro j _
    congr 2
    exact_mod_cast (show m - (b + 1) + 1 + j = m - (b + 1) + (j + 1) by omega)

private theorem choose_eq_prod_div_factorial (q b : ℕ) (h2b : 2 * b ≤ q) :
    (Nat.choose (q - b) b : ℝ) =
      (∏ j ∈ range b, ((q - 2 * b + 1 + j : ℕ) : ℝ)) / (b.factorial : ℝ) := by
  have h1 : Nat.choose (q - b) b * b.factorial = (q - b).descFactorial b := by
    rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose (q - b) b).symm
  have hdesc : (q - b).descFactorial b = ∏ j ∈ range b, (q - 2 * b + 1 + j) := by
    rw [Nat.descFactorial_eq_prod_range]
    apply prod_nbij (fun j => b - 1 - j)
    · intro j hj; exact mem_range.mpr (by have := mem_range.mp hj; omega)
    · intro j₁ hj₁ j₂ hj₂ h
      dsimp at h
      have := mem_range.mp hj₁; have := mem_range.mp hj₂; omega
    · intro j hj
      have := mem_range.mp hj
      exact ⟨b - 1 - j, mem_range.mpr (by omega), by dsimp; omega⟩
    · intro j hj
      have := mem_range.mp hj
      omega
  rw [eq_div_iff (by positivity : (b.factorial : ℝ) ≠ 0)]
  exact_mod_cast h1.trans hdesc

/-- Each term in the inclusion-exclusion sum satisfies `0 ≤ C(q-b, b) * DR(m-b) / DR m ≤ 1 / b!`
whenever `q ≤ 2 * m`. -/
private theorem abs_choose_mul_DR_div_le (q m b : ℕ) (hqm : q ≤ 2 * m) :
    |(-1 : ℝ) ^ b * (Nat.choose (q - b) b : ℝ) * (DR (m - b) / DR m)| ≤
      1 / (b.factorial : ℝ) := by
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (div_nonneg (DR_pos _).le (DR_pos _).le)]
  by_cases h2b : 2 * b ≤ q
  · have hbm : b ≤ m := by omega
    rw [choose_eq_prod_div_factorial q b h2b, DR_eq_prod_mul m b hbm]
    have hDRpos : DR (m - b) ≠ 0 := (DR_pos _).ne'
    have hprod_pos : (∏ j ∈ range b, (2 * ((m - b + j : ℕ) : ℝ) + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => by positivity
    have hdiv : DR (m - b) / ((∏ j ∈ range b, (2 * ((m - b + j : ℕ) : ℝ) + 1)) * DR (m - b)) =
        (∏ j ∈ range b, (2 * ((m - b + j : ℕ) : ℝ) + 1))⁻¹ := by
      field_simp [hDRpos, hprod_pos]
    rw [hdiv, div_mul_eq_mul_div, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    have hle1 : (∏ j ∈ range b,
        ((q - 2 * b + 1 + j : ℕ) : ℝ) * (2 * ((m - b + j : ℕ) : ℝ) + 1)⁻¹) ≤ 1 := by
      have haux : ∀ s : Finset ℕ,
          (∀ j ∈ s, 0 ≤ ((q - 2 * b + 1 + j : ℕ) : ℝ) * (2 * ((m - b + j : ℕ) : ℝ) + 1)⁻¹ ∧
            ((q - 2 * b + 1 + j : ℕ) : ℝ) * (2 * ((m - b + j : ℕ) : ℝ) + 1)⁻¹ ≤ 1) →
          0 ≤ (∏ j ∈ s, ((q - 2 * b + 1 + j : ℕ) : ℝ) * (2 * ((m - b + j : ℕ) : ℝ) + 1)⁻¹) ∧
          (∏ j ∈ s, ((q - 2 * b + 1 + j : ℕ) : ℝ) * (2 * ((m - b + j : ℕ) : ℝ) + 1)⁻¹) ≤ 1 := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have h1 := hs a (mem_insert_self a s)
          have h2 := ih fun j hj => hs j (mem_insert_of_mem hj)
          exact ⟨by nlinarith, by nlinarith⟩
      refine (haux (range b) fun j _ => ⟨by positivity, ?_⟩).2
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      have hnat : q - 2 * b + 1 + j ≤ 2 * (m - b + j) + 1 := by omega
      exact_mod_cast hnat
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have hpos : (0 : ℝ) ≤ ((b.factorial : ℝ))⁻¹ := by positivity
    nlinarith
  · have hcz : Nat.choose (q - b) b = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hcz]

/-- Reusable tail-dominated limit for alternating inclusion-exclusion sums. -/
private theorem tendsto_alt_choose_DR_ratio (q m : ℕ → ℕ) (c : ℝ) (hc0 : 0 < c)
    (hqm : ∀ᶠ n in Filter.atTop, q n ≤ 2 * m n)
    (hm : Filter.Tendsto (fun n => (m n : ℝ)) Filter.atTop Filter.atTop)
    (hqc : Filter.Tendsto (fun n => (q n : ℝ) / (2 * (m n : ℝ))) Filter.atTop (nhds c)) :
    Filter.Tendsto
      (fun n => ∑ b ∈ range (q n / 2 + 1),
        (-1 : ℝ) ^ b * (Nat.choose (q n - b) b : ℝ) * (DR (m n - b) / DR (m n)))
      Filter.atTop (nhds (Real.exp (-c))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Partial sums of `(-c)^b / b!` converge to `exp (-c)`.
  have hexp_sum : Filter.Tendsto
      (fun M => ∑ b ∈ range M, (-c) ^ b / (b.factorial : ℝ))
      Filter.atTop (nhds (Real.exp (-c))) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (-c)).tendsto_sum_nat
    simpa [Real.exp_eq_exp_ℝ] using h
  -- Step 2: Tail `∑' k, 1 / (k + M)!` tends to 0 as `M → ∞`.
  have hsum1 : Summable (fun b : ℕ => (1 : ℝ) / (b.factorial : ℝ)) := by
    simpa using Real.summable_pow_div_factorial (1 : ℝ)
  have htail1 : Filter.Tendsto
      (fun M => ∑' k : ℕ, (1 : ℝ) / ((k + M).factorial : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 := hsum1.hasSum.tendsto_sum_nat
    have heq : (fun M => ∑' k : ℕ, (1 : ℝ) / ((k + M).factorial : ℝ)) =
        fun M => (∑' b : ℕ, (1 : ℝ) / (b.factorial : ℝ)) -
          ∑ b ∈ range M, (1 : ℝ) / (b.factorial : ℝ) := by
      funext M
      have hsplit := hsum1.sum_add_tsum_nat_add M
      linarith
    rw [heq]
    have h0 := (tendsto_const_nhds (x := ∑' b : ℕ, (1 : ℝ) / (b.factorial : ℝ))).sub h1
    rw [sub_self] at h0
    exact h0
  -- Pick `M` so both the exponential truncation error and the `1 / b!` tail are `< ε / 3`.
  have hM_ev : ∀ᶠ M in Filter.atTop,
      |∑ b ∈ range M, (-c) ^ b / (b.factorial : ℝ) - Real.exp (-c)| < ε / 3 ∧
      (∑' k : ℕ, (1 : ℝ) / ((k + M).factorial : ℝ)) < ε / 3 := by
    have h1 : ∀ᶠ M in Filter.atTop,
        |∑ b ∈ range M, (-c) ^ b / (b.factorial : ℝ) - Real.exp (-c)| < ε / 3 := by
      have := (Metric.tendsto_atTop.mp hexp_sum) (ε / 3) (by linarith)
      obtain ⟨N, hN⟩ := this
      exact Filter.eventually_atTop.mpr ⟨N, fun M hM => by
        simpa [Real.dist_eq] using hN M hM⟩
    have h2 : ∀ᶠ M in Filter.atTop,
        (∑' k : ℕ, (1 : ℝ) / ((k + M).factorial : ℝ)) < ε / 3 := by
      have := (Metric.tendsto_atTop.mp htail1) (ε / 3) (by linarith)
      obtain ⟨N, hN⟩ := this
      exact Filter.eventually_atTop.mpr ⟨N, fun M hM => by
        have hpos : 0 ≤ ∑' k : ℕ, (1 : ℝ) / ((k + M).factorial : ℝ) :=
          tsum_nonneg fun k => by positivity
        have hd := hN M hM
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos] at hd
        exact hd⟩
    exact h1.and h2
  obtain ⟨M, hM1, hM2⟩ := hM_ev.exists
  -- Step 3: `q n → ∞` since `m n → ∞` and `q n / (2 * m n) → c > 0`.
  have hq_top : Filter.Tendsto (fun n => (q n : ℝ)) Filter.atTop Filter.atTop := by
    have h2m : Filter.Tendsto (fun n => 2 * (m n : ℝ)) Filter.atTop Filter.atTop :=
      hm.const_mul_atTop (by norm_num)
    have hprod := Filter.Tendsto.atTop_mul_pos hc0 h2m hqc
    refine hprod.congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0] with n hn
    have hne : (2 * (m n : ℝ)) ≠ 0 := by linarith
    field_simp [hne]
  -- Step 4: For each fixed `b < M`, term `b` converges to `(-c)^b / b!`.
  have hterm_tendsto : ∀ b : ℕ,
      Filter.Tendsto
        (fun n => (-1 : ℝ) ^ b * (Nat.choose (q n - b) b : ℝ) * (DR (m n - b) / DR (m n)))
        Filter.atTop (nhds ((-c) ^ b / (b.factorial : ℝ))) := by
    intro b
    have hfactor : ∀ j : ℕ,
        Filter.Tendsto
          (fun n => ((q n - 2 * b + 1 + j : ℕ) : ℝ) / (2 * ((m n - b + j : ℕ) : ℝ) + 1))
          Filter.atTop (nhds c) := by
      intro j
      have hnum : Filter.Tendsto
          (fun n => ((q n - 2 * b + 1 + j : ℕ) : ℝ) / (2 * (m n : ℝ)))
          Filter.atTop (nhds c) := by
        have hshift : Filter.Tendsto
            (fun n => ((1 + j : ℕ) - (2 * b : ℝ)) / (2 * (m n : ℝ)))
            Filter.atTop (nhds 0) := by
          exact tendsto_const_nhds.div_atTop (hm.const_mul_atTop (by norm_num))
        have hadd := hqc.add hshift
        rw [add_zero] at hadd
        refine hadd.congr' ?_
        filter_upwards [hq_top.eventually_ge_atTop (2 * b : ℝ)] with n hn
        have h2b : 2 * b ≤ q n := by exact_mod_cast hn
        have hcast : ((q n - 2 * b + 1 + j : ℕ) : ℝ) = (q n : ℝ) - 2 * (b : ℝ) + 1 + (j : ℝ) := by
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub h2b]
          push_cast; ring
        rw [hcast]; push_cast; ring
      have hden : Filter.Tendsto
          (fun n => (2 * ((m n - b + j : ℕ) : ℝ) + 1) / (2 * (m n : ℝ)))
          Filter.atTop (nhds 1) := by
        have hshift : Filter.Tendsto
            (fun n => (2 * (j : ℝ) - 2 * (b : ℝ) + 1) / (2 * (m n : ℝ)))
            Filter.atTop (nhds 0) := by
          exact tendsto_const_nhds.div_atTop (hm.const_mul_atTop (by norm_num))
        have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add hshift
        rw [add_zero] at hadd
        refine hadd.congr' ?_
        filter_upwards [hm.eventually_ge_atTop ((b : ℝ) + 1)] with n hn
        have hbm : b ≤ m n := by
          have : (b : ℝ) ≤ (m n : ℝ) := by linarith
          exact_mod_cast this
        have hne : (m n : ℝ) ≠ 0 := by linarith
        rw [Nat.cast_add, Nat.cast_sub hbm]
        field_simp [hne]
        ring
      have hdiv := hnum.div hden one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [hm.eventually_gt_atTop 0] with n hn
      have hne : (2 * (m n : ℝ)) ≠ 0 := by linarith
      dsimp only [Pi.div_apply]
      rw [div_div_div_cancel_right₀ hne]
    have hprod : Filter.Tendsto
        (fun n => ∏ j ∈ range b,
          (((q n - 2 * b + 1 + j : ℕ) : ℝ) / (2 * ((m n - b + j : ℕ) : ℝ) + 1)))
        Filter.atTop (nhds (c ^ b)) := by
      have hprod_aux : ∀ s : Finset ℕ, Filter.Tendsto
          (fun n => ∏ j ∈ s,
            (((q n - 2 * b + 1 + j : ℕ) : ℝ) / (2 * ((m n - b + j : ℕ) : ℝ) + 1)))
          Filter.atTop (nhds (∏ _j ∈ s, c)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp only [Finset.prod_insert ha]
          exact (hfactor a).mul ih
      simpa [Finset.prod_const, Finset.card_range] using hprod_aux (range b)
    have hscaled : Filter.Tendsto
        (fun n => (-1 : ℝ) ^ b *
          ((∏ j ∈ range b,
            (((q n - 2 * b + 1 + j : ℕ) : ℝ) / (2 * ((m n - b + j : ℕ) : ℝ) + 1))) /
            (b.factorial : ℝ)))
        Filter.atTop (nhds ((-c) ^ b / (b.factorial : ℝ))) := by
      have h1 := (hprod.div_const (b.factorial : ℝ)).const_mul ((-1 : ℝ) ^ b)
      have heq : (-1 : ℝ) ^ b * (c ^ b / (b.factorial : ℝ)) = (-c) ^ b / (b.factorial : ℝ) := by
        rw [neg_eq_neg_one_mul, mul_pow]; ring
      rwa [heq] at h1
    refine hscaled.congr' ?_
    filter_upwards [hq_top.eventually_ge_atTop (2 * b : ℝ),
      hm.eventually_ge_atTop (b : ℝ)] with n hqn hmn
    have h2b : 2 * b ≤ q n := by exact_mod_cast hqn
    have hbm : b ≤ m n := by exact_mod_cast hmn
    rw [choose_eq_prod_div_factorial (q n) b h2b, DR_eq_prod_mul (m n) b hbm]
    have hDRpos : DR (m n - b) ≠ 0 := (DR_pos _).ne'
    have hprod_pos : (∏ j ∈ range b, (2 * ((m n - b + j : ℕ) : ℝ) + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => by positivity
    rw [Finset.prod_div_distrib]
    field_simp [hDRpos, hprod_pos]
  -- Finite sum over `b ∈ range M` converges to `∑ b ∈ range M, (-c)^b / b!`.
  have hfin_sum : Filter.Tendsto
      (fun n => ∑ b ∈ range M,
        (-1 : ℝ) ^ b * (Nat.choose (q n - b) b : ℝ) * (DR (m n - b) / DR (m n)))
      Filter.atTop (nhds (∑ b ∈ range M, (-c) ^ b / (b.factorial : ℝ))) := by
    have hsum_aux : ∀ s : Finset ℕ, Filter.Tendsto
        (fun n => ∑ b ∈ s,
          (-1 : ℝ) ^ b * (Nat.choose (q n - b) b : ℝ) * (DR (m n - b) / DR (m n)))
        Filter.atTop (nhds (∑ b ∈ s, (-c) ^ b / (b.factorial : ℝ))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hterm_tendsto a).add ih
    exact hsum_aux (range M)
  have hfin_ev : ∀ᶠ n in Filter.atTop,
      |∑ b ∈ range M,
          (-1 : ℝ) ^ b * (Nat.choose (q n - b) b : ℝ) * (DR (m n - b) / DR (m n)) -
        ∑ b ∈ range M, (-c) ^ b / (b.factorial : ℝ)| < ε / 3 := by
    have := (Metric.tendsto_atTop.mp hfin_sum) (ε / 3) (by linarith)
    obtain ⟨N, hN⟩ := this
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by
      simpa [Real.dist_eq] using hN n hn⟩
  have hcomb : ∀ᶠ n in Filter.atTop,
      q n ≤ 2 * m n ∧ 2 * M ≤ q n ∧
      |∑ b ∈ range M,
          (-1 : ℝ) ^ b * (Nat.choose (q n - b) b : ℝ) * (DR (m n - b) / DR (m n)) -
        ∑ b ∈ range M, (-c) ^ b / (b.factorial : ℝ)| < ε / 3 := by
    filter_upwards [hqm, hq_top.eventually_ge_atTop (2 * M : ℝ), hfin_ev] with n h1 h2 h3
    exact ⟨h1, by exact_mod_cast h2, h3⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hcomb
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hqmn, h2M, hfin⟩ := hN n hn
  rw [Real.dist_eq]
  have hMle : M ≤ q n / 2 + 1 := by omega
  have hsplit : ∑ b ∈ range (q n / 2 + 1),
        (-1 : ℝ) ^ b * (Nat.choose (q n - b) b : ℝ) * (DR (m n - b) / DR (m n)) =
      (∑ b ∈ range M,
        (-1 : ℝ) ^ b * (Nat.choose (q n - b) b : ℝ) * (DR (m n - b) / DR (m n))) +
      (∑ b ∈ Ico M (q n / 2 + 1),
        (-1 : ℝ) ^ b * (Nat.choose (q n - b) b : ℝ) * (DR (m n - b) / DR (m n))) := by
    rw [Finset.sum_range_add_sum_Ico _ hMle]
  rw [hsplit]
  have htail_bound :
      |∑ b ∈ Ico M (q n / 2 + 1),
        (-1 : ℝ) ^ b * (Nat.choose (q n - b) b : ℝ) * (DR (m n - b) / DR (m n))| < ε / 3 := by
    calc |∑ b ∈ Ico M (q n / 2 + 1),
            (-1 : ℝ) ^ b * (Nat.choose (q n - b) b : ℝ) * (DR (m n - b) / DR (m n))|
        ≤ ∑ b ∈ Ico M (q n / 2 + 1),
            |(-1 : ℝ) ^ b * (Nat.choose (q n - b) b : ℝ) * (DR (m n - b) / DR (m n))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ Ico M (q n / 2 + 1), (1 : ℝ) / (b.factorial : ℝ) :=
          Finset.sum_le_sum fun b _ => abs_choose_mul_DR_div_le (q n) (m n) b hqmn
      _ = ∑ k ∈ range (q n / 2 + 1 - M), (1 : ℝ) / ((k + M).factorial : ℝ) := by
          apply Finset.sum_nbij (fun b => b - M)
          · intro b hb; exact mem_range.mpr (by have := mem_Ico.mp hb; omega)
          · intro b₁ hb₁ b₂ hb₂ h
            dsimp at h
            have := mem_Ico.mp hb₁; have := mem_Ico.mp hb₂; omega
          · intro k hk
            have := mem_range.mp hk
            exact ⟨k + M, mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp; omega⟩
          · intro b hb; have := mem_Ico.mp hb; rw [Nat.sub_add_cancel this.1]
      _ ≤ ∑' k, (1 : ℝ) / ((k + M).factorial : ℝ) := by
          have hsum_shift : Summable (fun k : ℕ => (1 : ℝ) / ((k + M).factorial : ℝ)) :=
            (summable_nat_add_iff M).mpr hsum1
          exact hsum_shift.sum_le_tsum _ (fun k _ => by positivity)
      _ < ε / 3 := hM2
  have htri :
      |((∑ b ∈ range M,
          (-1 : ℝ) ^ b * (Nat.choose (q n - b) b : ℝ) * (DR (m n - b) / DR (m n))) +
        (∑ b ∈ Ico M (q n / 2 + 1),
          (-1 : ℝ) ^ b * (Nat.choose (q n - b) b : ℝ) * (DR (m n - b) / DR (m n)))) -
        Real.exp (-c)| ≤
      |∑ b ∈ range M,
          (-1 : ℝ) ^ b * (Nat.choose (q n - b) b : ℝ) * (DR (m n - b) / DR (m n)) -
        ∑ b ∈ range M, (-c) ^ b / (b.factorial : ℝ)| +
      |∑ b ∈ range M, (-c) ^ b / (b.factorial : ℝ) - Real.exp (-c)| +
      |∑ b ∈ Ico M (q n / 2 + 1),
        (-1 : ℝ) ^ b * (Nat.choose (q n - b) b : ℝ) * (DR (m n - b) / DR (m n))| := by
    have hre :
        ((∑ b ∈ range M,
            (-1 : ℝ) ^ b * (Nat.choose (q n - b) b : ℝ) * (DR (m n - b) / DR (m n))) +
          (∑ b ∈ Ico M (q n / 2 + 1),
            (-1 : ℝ) ^ b * (Nat.choose (q n - b) b : ℝ) * (DR (m n - b) / DR (m n)))) -
          Real.exp (-c) =
        ((∑ b ∈ range M,
            (-1 : ℝ) ^ b * (Nat.choose (q n - b) b : ℝ) * (DR (m n - b) / DR (m n)) -
          ∑ b ∈ range M, (-c) ^ b / (b.factorial : ℝ)) +
         (∑ b ∈ range M, (-c) ^ b / (b.factorial : ℝ) - Real.exp (-c))) +
        (∑ b ∈ Ico M (q n / 2 + 1),
          (-1 : ℝ) ^ b * (Nat.choose (q n - b) b : ℝ) * (DR (m n - b) / DR (m n))) := by ring
    rw [hre]
    linarith [abs_add_le
      ((∑ b ∈ range M,
          (-1 : ℝ) ^ b * (Nat.choose (q n - b) b : ℝ) * (DR (m n - b) / DR (m n)) -
        ∑ b ∈ range M, (-c) ^ b / (b.factorial : ℝ)) +
       (∑ b ∈ range M, (-c) ^ b / (b.factorial : ℝ) - Real.exp (-c)))
      (∑ b ∈ Ico M (q n / 2 + 1),
        (-1 : ℝ) ^ b * (Nat.choose (q n - b) b : ℝ) * (DR (m n - b) / DR (m n))),
      abs_add_le
        (∑ b ∈ range M,
          (-1 : ℝ) ^ b * (Nat.choose (q n - b) b : ℝ) * (DR (m n - b) / DR (m n)) -
          ∑ b ∈ range M, (-c) ^ b / (b.factorial : ℝ))
        (∑ b ∈ range M, (-c) ^ b / (b.factorial : ℝ) - Real.exp (-c))]
  linarith

end LinearChordBubblesComplete

open LinearChordBubblesComplete Finset

/-- **Formal contour-integral formula for bubble counts.** Let $G(s, w, y)$ be the power series
in $\mathbb{Q}[[s, w, y]]$ given by
$$G = \left(1 - \frac{y^2}{1 - sy + y^2}\right)^{-2} \left(\frac{1}{1 - wsy + w^2y^2} - 1\right),$$
and write $[s^a w^p y^m]\,G$ for its coefficient of $s^a w^p y^m$. For integers $n, p \ge 0$ let
$B_{n,p}$ be the total number of bubbles of size $p$ in all linear chord diagrams on $2n$
vertices. Then for all integers $n, p \ge 0$ (including $n = 0$)
$$\sum_{k \ge 0} \frac{(2k)!}{2^k\, k!}\, [s^{2k} w^p y^{2n}]\,G = B_{n,p} \quad\text{and}\quad
\sum_{k \ge 0} \frac{(2k)!}{2^k\, k!}\, [s^{2k} w^p y^{2n+1}]\,G = 0.$$

Each sum has only finitely many nonzero terms, since every power of $s$ in $G$ comes with at
least the same power of $y$. This is the termwise reading of the paper's formal contour
integral: integrating $x^{-1} e^{x^2/2} G(t/x, w, y)$ over $x$ and then replacing $t^{2k}$ by
$\int_0^\infty t^{2k} e^{-t}\,dt = (2k)!$ turns $s^{2k}$ into $(2k)!/(2^k k!)$. The literal
integrals diverge.

Source: Donovan Young, *Counting Bubbles in Linear Chord Diagrams*, Journal of Integer
Sequences 27 (2024), Article 24.4.2, Theorem 1 (`jis-2024-24.4.2-thm-1`). -/
public theorem bubbleCount_formal_contour_integral :
    let s : MvPowerSeries (Fin 3) ℚ := MvPowerSeries.X 0
    let w : MvPowerSeries (Fin 3) ℚ := MvPowerSeries.X 1
    let y : MvPowerSeries (Fin 3) ℚ := MvPowerSeries.X 2
    let G : MvPowerSeries (Fin 3) ℚ :=
      ((1 - y ^ 2 * (1 - s * y + y ^ 2)⁻¹) ^ 2)⁻¹ * ((1 - w * s * y + w ^ 2 * y ^ 2)⁻¹ - 1)
    (∀ n p : ℕ, (∑ᶠ k : ℕ, ((2 * k).factorial / (2 ^ k * k.factorial) : ℚ) *
        MvPowerSeries.coeff (Finsupp.single 0 (2 * k) + Finsupp.single 1 p +
          Finsupp.single 2 (2 * n)) G) = bubbleCount n p) ∧
    ∀ n p : ℕ, (∑ᶠ k : ℕ, ((2 * k).factorial / (2 ^ k * k.factorial) : ℚ) *
        MvPowerSeries.coeff (Finsupp.single 0 (2 * k) + Finsupp.single 1 p +
          Finsupp.single 2 (2 * n + 1)) G) = 0 := by
  refine ⟨fun n p => ?_, fun n p => ?_⟩
  · simpa [D, idx] using sum_D_coeff_G_even n p
  · apply finsum_eq_zero_of_forall_eq_zero
    intro k
    change ((2 * k).factorial / (2 ^ k * k.factorial) : ℚ) *
        MvPowerSeries.coeff (idx (2 * k) p (2 * n + 1)) _ = 0
    rw [coeff_G, ite_eq_right (by omega), mul_zero]

/-- **Closed form of the bubble generating function.** In $\mathbb{Q}[[t, w, y]]$ let
$D = 1 - w(1 - wy)$ and let $I(t, w, y)$ be the power series
$$I = \frac{(1-w)^2 (1-wy)^2}{(1+w^2y)\,D^2}
\exp\!\left(\frac{y}{2}\left(\frac{tw}{1+w^2y}\right)^2\right) +
\left(\frac{(2 - w(y+2)(1 + y(1 - w(2-wy))))\,wy}{D^2} + \frac{(1-wy)\,t^2 w y^3}{D}\right)
\exp\!\left(\frac{t^2 y}{2}\right),$$
and write $[t^m w^p y^n]\,I$ for its coefficient of $t^m w^p y^n$. For integers $n, p \ge 0$ let
$B_{n,p}$ be the total number of bubbles of size $p$ in all linear chord diagrams on $2n$
vertices. Then for all integers $n \ge 1$ and $p \ge 0$
$$\sum_{m \ge 0} m!\, [t^m w^p y^n]\,I = B_{n,p}.$$

The sum has only finitely many nonzero terms, since $t$ occurs in $I$ only as $t^2$ times a
factor $y$. Replacing $t^m$ by $m! = \int_0^\infty t^m e^{-t}\,dt$ reads the formula as a formal
Laplace transform in $t$, as in the paper's proofs of Lemmas 3 and 4, so that the left side is
the coefficient of $y^n w^p$ of the paper's $B(y, w) = \sum_{n,p} B_{n,p} y^n w^p$. The case
$n = 0$ is excluded: the printed formula has constant term $1$ while $B_{0,0} = 0$ (the paper's
residue computation in its contour variable $x$ omits the residue $-1$ at $x = 0$; Theorem 1
gives constant term $0$).

Source: Donovan Young, *Counting Bubbles in Linear Chord Diagrams*, Journal of Integer
Sequences 27 (2024), Article 24.4.2, Corollary 2 (`jis-2024-24.4.2-cor-2`). -/
public theorem bubbleCount_formal_laplace_closed_form :
    let t : MvPowerSeries (Fin 3) ℚ := MvPowerSeries.X 0
    let w : MvPowerSeries (Fin 3) ℚ := MvPowerSeries.X 1
    let y : MvPowerSeries (Fin 3) ℚ := MvPowerSeries.X 2
    let D : MvPowerSeries (Fin 3) ℚ := 1 - w * (1 - w * y)
    let integrand : MvPowerSeries (Fin 3) ℚ :=
      (1 - w) ^ 2 * (1 - w * y) ^ 2 * ((1 + w ^ 2 * y) * D ^ 2)⁻¹ *
          PowerSeries.subst ((2⁻¹ : ℚ) • (y * (t * w * (1 + w ^ 2 * y)⁻¹) ^ 2))
            (PowerSeries.exp ℚ) +
        ((2 - w * (y + 2) * (1 + y * (1 - w * (2 - w * y)))) * (D ^ 2)⁻¹ * (w * y) +
            (1 - w * y) * D⁻¹ * (t ^ 2 * w * y ^ 3)) *
          PowerSeries.subst ((2⁻¹ : ℚ) • (t ^ 2 * y)) (PowerSeries.exp ℚ)
    ∀ n p : ℕ, 1 ≤ n →
      (∑ᶠ m : ℕ, (m.factorial : ℚ) *
        MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 p + Finsupp.single 2 n)
          integrand) = bubbleCount n p := by
  intro t w y D0 integrand n p hn
  let A2 : Q3 := (1 - w) ^ 2 * (1 - w * y) ^ 2 * ((1 + w ^ 2 * y) * D0 ^ 2)⁻¹
  let B2 : Q3 := (2 - w * (y + 2) * (1 + y * (1 - w * (2 - w * y)))) * (D0 ^ 2)⁻¹ * (w * y)
  let C2 : Q3 := (1 - w * y) * D0⁻¹ * (w * y ^ 2)
  let r : Q3 := w * (1 + w ^ 2 * y)⁻¹
  let G1 : Q3 :=
    (1 + 2 * y * (1 - t)⁻¹ + y ^ 2 * ((1 - t) ^ 2)⁻¹) * ((1 - w * t + w ^ 2 * y)⁻¹ - 1)
  -- Establish `IndepT` for `D0, A2, B2, C2, r`.
  have h1w : IndepT (1 - w) := indepT_sub indepT_one indepT_w
  have hwy : IndepT (w * y) := indepT_mul indepT_w indepT_y
  have h1wy : IndepT (1 - w * y) := indepT_sub indepT_one hwy
  have hD0 : IndepT D0 := indepT_sub indepT_one (indepT_mul indepT_w h1wy)
  have hp1 : IndepT (1 + w ^ 2 * y) :=
    indepT_add indepT_one (indepT_mul (indepT_pow indepT_w 2) indepT_y)
  have hD0_inv : IndepT D0⁻¹ := indepT_inv_of_constantCoeff_one hD0 (by simp [D0, w, y])
  have hD02_inv : IndepT (D0 ^ 2)⁻¹ :=
    indepT_inv_of_constantCoeff_one (indepT_pow hD0 2) (by simp [D0, w, y])
  have hp1_inv : IndepT (1 + w ^ 2 * y)⁻¹ :=
    indepT_inv_of_constantCoeff_one hp1 (by simp [w, y])
  have hpD_inv : IndepT ((1 + w ^ 2 * y) * D0 ^ 2)⁻¹ :=
    indepT_inv_of_constantCoeff_one (indepT_mul hp1 (indepT_pow hD0 2)) (by simp [D0, w, y])
  have hA2 : IndepT A2 :=
    indepT_mul (indepT_mul (indepT_pow h1w 2) (indepT_pow h1wy 2)) hpD_inv
  have hB2 : IndepT B2 := by
    have h2 : IndepT (2 : Q3) := by
      rw [show (2 : Q3) = 1 + 1 by norm_num]
      exact indepT_add indepT_one indepT_one
    have hpoly : IndepT (2 - w * (y + 2) * (1 + y * (1 - w * (2 - w * y)))) :=
      indepT_sub h2 (indepT_mul (indepT_mul indepT_w (indepT_add indepT_y h2))
        (indepT_add indepT_one (indepT_mul indepT_y
          (indepT_sub indepT_one (indepT_mul indepT_w (indepT_sub h2 hwy))))))
    exact indepT_mul (indepT_mul hpoly hD02_inv) hwy
  have hC2 : IndepT C2 :=
    indepT_mul (indepT_mul h1wy hD0_inv) (indepT_mul indepT_w (indepT_pow indepT_y 2))
  have hr : IndepT r := indepT_mul indepT_w hp1_inv
  have hyr2 : IndepT (y * r ^ 2) := indepT_mul indepT_y (indepT_pow hr 2)
  -- Split `integrand` into its three additive pieces.
  have hint_eq : integrand =
      A2 * PowerSeries.subst ((2⁻¹ : ℚ) • (t ^ 2 * (y * r ^ 2))) (PowerSeries.exp ℚ) +
      B2 * PowerSeries.subst ((2⁻¹ : ℚ) • (t ^ 2 * y)) (PowerSeries.exp ℚ) +
      t ^ 2 * ((y * C2) * PowerSeries.subst ((2⁻¹ : ℚ) • (t ^ 2 * y)) (PowerSeries.exp ℚ)) := by
    dsimp only [integrand, A2, B2, C2, r]
    have harg : y * (t * w * (1 + w ^ 2 * y)⁻¹) ^ 2 =
        t ^ 2 * (y * (w * (1 + w ^ 2 * y)⁻¹) ^ 2) := by
      ring
    rw [harg]; ring
  -- Evaluate `coeff (idx m p n) integrand` for every `m : ℕ`.
  have hcoeff_t2 : ∀ f : Q3, ∀ m' : ℕ,
      MvPowerSeries.coeff (idx m' p n) (t ^ 2 * f) =
        if 2 ≤ m' then MvPowerSeries.coeff (idx (m' - 2) p n) f else 0 := by
    intro f m'
    have ht2 : t ^ 2 = MvPowerSeries.monomial (idx 2 0 0) (1 : ℚ) := by
      simp [t, MvPowerSeries.X, MvPowerSeries.monomial_pow, idx]
    rw [ht2, MvPowerSeries.coeff_mul]
    by_cases hm2 : 2 ≤ m'
    · rw [ite_eq_left hm2]
      have hsum : idx 2 0 0 + idx (m' - 2) p n = idx m' p n := by
        ext i; fin_cases i
        · simp [idx]; omega
        · simp [idx]
        · simp [idx]
      rw [sum_eq_single (idx 2 0 0, idx (m' - 2) p n)]
      · rw [MvPowerSeries.coeff_monomial, ite_eq_left rfl, one_mul]
      · intro x hx hne
        have hmem := Finset.mem_antidiagonal.mp hx
        by_cases hx1 : x.1 = idx 2 0 0
        · exfalso; apply hne
          have : idx 2 0 0 + x.2 = idx 2 0 0 + idx (m' - 2) p n :=
            calc idx 2 0 0 + x.2 = x.1 + x.2 := by rw [hx1]
              _ = idx m' p n := hmem
              _ = idx 2 0 0 + idx (m' - 2) p n := hsum.symm
          exact Prod.ext hx1 (add_left_cancel this)
        · rw [MvPowerSeries.coeff_monomial, ite_eq_right hx1, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr hsum))
    · rw [ite_eq_right hm2]
      apply sum_eq_zero; intro x hx
      have hmem := Finset.mem_antidiagonal.mp hx
      have hne : x.1 ≠ idx 2 0 0 := fun h1 => by
        have h0 := congrArg (fun g : Fin 3 →₀ ℕ => g 0) hmem
        simp only [Finsupp.add_apply, h1, idx_apply_zero] at h0; omega
      rw [MvPowerSeries.coeff_monomial, ite_eq_right hne, zero_mul]
  -- Show that for every `k : ℕ`, `(2k)! * coeff (idx (2k) p n) integrand` matches `D k * coeff G1`.
  have hterm_even : ∀ k : ℕ,
      ((2 * k).factorial : ℚ) * MvPowerSeries.coeff (idx (2 * k) p n) integrand =
        if k ≤ n then D k * MvPowerSeries.coeff (idx (2 * k) p (n - k)) G1 else 0 := by
    intro k
    rw [hint_eq, map_add, map_add, hcoeff_t2,
      coeff_indepT_mul_exp hA2 hyr2 (2 * k) p n,
      coeff_indepT_mul_exp hB2 indepT_y (2 * k) p n]
    have hdiv2k : 2 ∣ 2 * k := dvd_mul_right 2 k
    rw [ite_eq_left hdiv2k, ite_eq_left hdiv2k, Nat.mul_div_cancel_left k (by omega)]
    -- Rewrite the `y^k` powers using `coeff_y_pow_mul`.
    have hA_pow : A2 * (y * r ^ 2) ^ k = y ^ k * (A2 * r ^ (2 * k)) := by
      rw [mul_pow, ← pow_mul]; ring
    have hB_pow : B2 * y ^ k = y ^ k * B2 := mul_comm _ _
    rw [hA_pow, hB_pow, coeff_y_pow_mul k, coeff_y_pow_mul k]
    simp only [idx_apply_zero, idx_apply_one, idx_apply_two]
    by_cases hkn : k ≤ n
    · rw [ite_eq_left hkn, ite_eq_left hkn, ite_eq_left hkn]
      -- Compute the third term (the `t^2 * y * C2 * exp` piece).
      have h3 : ((2 * k).factorial : ℚ) *
          (if 2 ≤ 2 * k then
            MvPowerSeries.coeff (idx (2 * k - 2) p n)
              (y * C2 * PowerSeries.subst ((2⁻¹ : ℚ) • (t ^ 2 * y)) (PowerSeries.exp ℚ))
          else 0) =
          D k * ((2 * k : ℕ) : ℚ) * MvPowerSeries.coeff (idx 0 p (n - k)) C2 := by
        cases k with
        | zero => simp
        | succ k =>
          rw [ite_eq_left (by omega : 2 ≤ 2 * (k + 1))]
          have hsub2 : 2 * (k + 1) - 2 = 2 * k := by omega
          rw [hsub2, coeff_indepT_mul_exp (indepT_mul indepT_y hC2) indepT_y (2 * k) p n,
            ite_eq_left (dvd_mul_right 2 k), Nat.mul_div_cancel_left k (by omega)]
          have hy_pow : y * C2 * y ^ k = y ^ (k + 1) * C2 := by rw [pow_succ]; ring
          rw [hy_pow, coeff_y_pow_mul (k + 1)]
          simp only [idx_apply_zero, idx_apply_one, idx_apply_two, ite_eq_left hkn]
          unfold D
          rw [pow_succ, Nat.factorial_succ]
          push_cast
          have hpos1 : (2 : ℚ) ^ k * (k.factorial : ℚ) ≠ 0 := by positivity
          have hpos2 : ((k : ℚ) + 1) ≠ 0 := by positivity
          field_simp [hpos1, hpos2]
      rw [mul_add, mul_add, h3]
      -- Now evaluate `coeff (idx (2 * k) p (n - k)) G1` via `G1_add_one_eq_partial_fraction`.
      have hne0 : idx (2 * k) p (n - k) ≠ 0 := by
        intro h; rw [idx_eq_zero_iff] at h; omega
      have hG1_eq : MvPowerSeries.coeff (idx (2 * k) p (n - k)) G1 =
          MvPowerSeries.coeff (idx (2 * k) p (n - k)) (G1 + 1) := by
        rw [map_add, MvPowerSeries.coeff_one, ite_eq_right hne0, add_zero]
      rw [hG1_eq, G1_add_one_eq_partial_fraction]
      rw [map_add, map_add]
      have hr0 : MvPowerSeries.constantCoeff (r * t) = 0 := by simp [r, t]
      have ht0 : MvPowerSeries.constantCoeff (1 * t) = 0 := by simp [t]
      rw [inv_one_sub_eq_subst (r * t) hr0,
        coeff_indepT_mul_subst_mul_X0 hA2 hr _ (2 * k) p (n - k),
        PowerSeries.coeff_mk, one_mul]
      have h1t : (1 - t : Q3) = 1 - 1 * t := by ring
      rw [h1t, inv_one_sub_eq_subst (1 * t) ht0, inv_one_sub_sq_eq_subst (1 * t) ht0,
        coeff_indepT_mul_subst_mul_X0 (indepT_sub hB2 hC2) indepT_one _ (2 * k) p (n - k),
        coeff_indepT_mul_subst_mul_X0 hC2 indepT_one _ (2 * k) p (n - k),
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, one_pow, mul_one, one_mul, map_sub]
      unfold D
      push_cast
      have hpos : (2 : ℚ) ^ k * (k.factorial : ℚ) ≠ 0 := by positivity
      field_simp [hpos]
      ring
    · simp only [ite_eq_right hkn, mul_zero, zero_add]
      -- Also the third term vanishes when `k > n`!
      have h3z : (if 2 ≤ 2 * k then
          MvPowerSeries.coeff (idx (2 * k - 2) p n)
            (y * C2 * PowerSeries.subst ((2⁻¹ : ℚ) • (t ^ 2 * y)) (PowerSeries.exp ℚ))
        else 0) = 0 := by
        cases k with
        | zero => omega
        | succ k =>
          rw [ite_eq_left (by omega : 2 ≤ 2 * (k + 1)), show 2 * (k + 1) - 2 = 2 * k by omega,
            coeff_indepT_mul_exp (indepT_mul indepT_y hC2) indepT_y (2 * k) p n,
            ite_eq_left (dvd_mul_right 2 k), Nat.mul_div_cancel_left k (by omega)]
          have hy_pow : y * C2 * y ^ k = y ^ (k + 1) * C2 := by rw [pow_succ]; ring
          rw [hy_pow, coeff_y_pow_mul (k + 1)]
          simp only [idx_apply_two, ite_eq_right hkn, mul_zero]
      rw [h3z, mul_zero]
  have hterm_odd : ∀ k : ℕ,
      MvPowerSeries.coeff (idx (2 * k + 1) p n) integrand = 0 := by
    intro k
    rw [hint_eq, map_add, map_add, hcoeff_t2,
      coeff_indepT_mul_exp hA2 hyr2 (2 * k + 1) p n,
      coeff_indepT_mul_exp hB2 indepT_y (2 * k + 1) p n]
    have hndiv : ¬(2 ∣ 2 * k + 1) := by omega
    rw [ite_eq_right hndiv, ite_eq_right hndiv, add_zero, zero_add]
    split_ifs with h2
    · rw [coeff_indepT_mul_exp (indepT_mul indepT_y hC2) indepT_y (2 * k + 1 - 2) p n,
        ite_eq_right (by omega)]
    · rfl
  -- Collapse the `finsum` over `m` to `∑ k ∈ range (n + 1)` and invoke Theorem 1!
  have hsupp : Function.support (fun m : ℕ => (m.factorial : ℚ) *
      MvPowerSeries.coeff (idx m p n) integrand) ⊆ (range (n + 1)).image (2 * ·) := by
    intro m hm
    rw [Function.mem_support] at hm
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hkn : k ≤ n := by
        by_contra hgt
        apply hm
        rw [hterm_even k, ite_eq_right hgt]
      exact mem_image.mpr ⟨k, mem_range.mpr (by omega), rfl⟩
    · exact False.elim (hm (by rw [hterm_odd k, mul_zero]))
  change (∑ᶠ m : ℕ, (m.factorial : ℚ) *
      MvPowerSeries.coeff (idx m p n) integrand) = bubbleCount n p
  rw [finsum_eq_sum_of_support_subset _ hsupp,
    sum_image (fun a _ b _ h => by omega)]
  have hsum_eq : ∑ k ∈ range (n + 1),
        ((2 * k).factorial : ℚ) * MvPowerSeries.coeff (idx (2 * k) p n) integrand =
      ∑ k ∈ range (n + 1), D k * MvPowerSeries.coeff (idx (2 * k) p (2 * n))
        (((1 - y ^ 2 * (1 - t * y + y ^ 2)⁻¹) ^ 2)⁻¹ *
          ((1 - w * t * y + w ^ 2 * y ^ 2)⁻¹ - 1)) := by
    apply sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [hterm_even k, ite_eq_left hkn, coeff_G_eq_coeff_G1 k p n hkn]
  rw [hsum_eq]
  have hthm1 := sum_D_coeff_G_even n p
  dsimp only at hthm1
  rw [← hthm1, finsum_eq_sum_of_support_subset]
  intro k hk
  rw [Function.mem_support] at hk
  rw [Finset.mem_coe, mem_range]
  by_contra hgt
  apply hk
  rw [coeff_G, ite_eq_right (by omega), mul_zero]

/-- **Limiting density of bubble sizes in linear chord diagrams.** Let $B_{n,p}$ be the total
number of bubbles of size $p$ over all linear chord diagrams on $2n$ vertices. Let $x$ be a real
number with $0 < x \le 2$, and let $(p_n)_{n \ge 0}$ be natural numbers with $p_0 = 0$,
$p_n \le 2n - 2$ for every $n \ge 1$, and $p_n / (n - 1) \to x$ as $n \to \infty$. Then
$$\frac{(n-1)\,B_{n,p_n}}{\sum_{p=1}^{2n-2} B_{n,p}} \to \frac{e\,(6-x)}{2\,(4e-2)}\,e^{-x/2}$$
as $n \to \infty$. The sum in the denominator leaves out the bubble sizes $2n - 1$ and $2n$; a
bubble of size $2n$ is a whole diagram without short chords.

The paper writes $B_{n,x(n-1)}$; since $x(n-1)$ need not be an integer, the limit is read along
integer sizes $p_n$ with $p_n/(n-1) \to x$, the scaling the paper's proof uses.

Source: Donovan Young, *Counting Bubbles in Linear Chord Diagrams*, Journal of Integer
Sequences 27 (2024), Article 24.4.2, Theorem 6 (`jis-2024-24.4.2-thm-6`). -/
public theorem tendsto_bubbleCount_density (x : ℝ) (hx0 : 0 < x) (hx2 : x ≤ 2)
    (p : ℕ → ℕ) (hp : ∀ n, p n ≤ 2 * n - 2)
    (hpx : Filter.Tendsto (fun n : ℕ => (p n : ℝ) / ((n : ℝ) - 1)) Filter.atTop (nhds x)) :
    Filter.Tendsto
      (fun n : ℕ => ((n : ℝ) - 1) * bubbleCount n (p n) /
        ∑ q ∈ Finset.Icc 1 (2 * n - 2), (bubbleCount n q : ℝ))
      Filter.atTop
      (nhds (Real.exp 1 * (6 - x) / (2 * (4 * Real.exp 1 - 2)) * Real.exp (-x / 2))) := by
  -- Step 1: `B_{n, 2n} / DR n → exp (-1)`.
  have hB2n : Filter.Tendsto (fun n : ℕ => (bubbleCount n (2 * n) : ℝ) / DR n)
      Filter.atTop (nhds (Real.exp (-1))) := by
    have hlim := tendsto_alt_choose_DR_ratio (fun n => 2 * n) id 1 one_pos
      (Filter.Eventually.of_forall fun _ => le_rfl)
      tendsto_natCast_atTop_atTop
      (by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        have h2ne : (2 * (n : ℝ)) ≠ 0 := by positivity
        exact (div_self h2ne).symm)
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hq := bubbleCount_eq_sum n (2 * n) (by omega) le_rfl
    have hr : (bubbleCount n (2 * n) : ℝ) =
        ∑ b ∈ range (n + 1), (-1 : ℝ) ^ b * (Nat.choose (2 * n - b) b : ℝ) * DR (n - b) := by
      have hcast := congrArg (Rat.cast (K := ℝ)) hq
      simp only [Rat.cast_natCast, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg,
        Rat.cast_one, ↓reduceIte,
        show ¬(2 * n ≤ 2 * n - 2) by omega, show ¬(2 * n ≤ 2 * n - 4) by omega,
        add_zero, show (2 * n) / 2 = n by omega] at hcast
      simpa [DR_eq_cast_D] using hcast
    rw [hr, div_eq_mul_inv, Finset.sum_mul, show (2 * n) / 2 = n by omega]
    dsimp only [id]
    apply sum_congr rfl
    intro b _; ring
  -- Step 2: Denominator `(∑ q ∈ Icc 1 (2n-2), B_{n,q}) / ((n - 1) * DR (n - 1)) → 4 - 2*e^(-1)`.
  have hden : Filter.Tendsto
      (fun n : ℕ => (∑ q ∈ Finset.Icc 1 (2 * n - 2), (bubbleCount n q : ℝ)) /
        (((n : ℝ) - 1) * DR (n - 1)))
      Filter.atTop (nhds (4 - 2 * Real.exp (-1))) := by
    have h4 : Filter.Tendsto (fun n : ℕ => (4 * (n : ℝ) - 5) / ((n : ℝ) - 1))
        Filter.atTop (nhds 4) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (4 : ℝ) - 1 / ((n : ℝ) - 1))
          Filter.atTop (nhds (4 - 0)) :=
        tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hne : ((n : ℝ) - 1) ≠ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      field_simp [hne]; ring
    have h2 : Filter.Tendsto (fun n : ℕ => (2 * (n : ℝ) - 1) / ((n : ℝ) - 1))
        Filter.atTop (nhds 2) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (2 : ℝ) + 1 / ((n : ℝ) - 1))
          Filter.atTop (nhds (2 + 0)) :=
        tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hne : ((n : ℝ) - 1) ≠ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      field_simp [hne]; ring
    have hcomb := h4.sub (h2.mul hB2n)
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    -- Use `sum_bubbleCount` and `bubbleCount n (2*n - 1) = 0`.
    have hsum_all : (∑ q ∈ Finset.Icc 1 (2 * n), (bubbleCount n q : ℝ)) =
        (4 * (n : ℝ) - 5) * DR (n - 1) := by
      have hq := sum_bubbleCount n hn
      have hcast := congrArg (Rat.cast (K := ℝ)) hq
      simp only [Rat.cast_sum, Rat.cast_natCast, Rat.cast_div, Rat.cast_mul, Rat.cast_sub,
        Rat.cast_ofNat, Rat.cast_pow] at hcast
      rw [hcast, DR, show 2 * (n - 1) = 2 * n - 2 by omega]
      ring
    have hB2nm1 : bubbleCount n (2 * n - 1) = 0 := by
      have hq := bubbleCount_eq_sum n (2 * n - 1) (by omega) (by omega)
      simp only [show ¬(2 * n - 1 = 2 * n) by omega, show ¬(2 * n - 1 ≤ 2 * n - 2) by omega,
        show ¬(2 * n - 1 ≤ 2 * n - 4) by omega, ↓reduceIte, add_zero, mul_zero, sum_const_zero,
        Nat.cast_eq_zero] at hq
      exact hq
    have hsplit : ∑ q ∈ Finset.Icc 1 (2 * n), (bubbleCount n q : ℝ) =
        (∑ q ∈ Finset.Icc 1 (2 * n - 2), (bubbleCount n q : ℝ)) +
        (bubbleCount n (2 * n - 1) : ℝ) + (bubbleCount n (2 * n) : ℝ) := by
      have h1 : Finset.Icc 1 (2 * n) = insert (2 * n) (Finset.Icc 1 (2 * n - 1)) := by
        ext q; simp only [mem_Icc, mem_insert]; omega
      have h2' : Finset.Icc 1 (2 * n - 1) = insert (2 * n - 1) (Finset.Icc 1 (2 * n - 2)) := by
        ext q; simp only [mem_Icc, mem_insert]; omega
      rw [h1, sum_insert (by simp; omega), h2', sum_insert (by simp; omega)]
      ring
    have hsub : ∑ q ∈ Finset.Icc 1 (2 * n - 2), (bubbleCount n q : ℝ) =
        (4 * (n : ℝ) - 5) * DR (n - 1) - (bubbleCount n (2 * n) : ℝ) := by
      rw [hB2nm1, Nat.cast_zero, add_zero] at hsplit
      linarith
    have hDRn : DR n = (2 * (n : ℝ) - 1) * DR (n - 1) := by
      have h := DR_succ (n - 1)
      rw [show n - 1 + 1 = n by omega, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h
      linarith
    have hDRpos : DR (n - 1) ≠ 0 := (DR_pos _).ne'
    have hDRnpos : DR n ≠ 0 := (DR_pos _).ne'
    have hnm1 : ((n : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [hsub]
    field_simp [hDRpos, hDRnpos, hnm1]
    rw [hDRn]
    ring
  -- Step 3: Numerator `B_{n, p n} / DR (n - 1) → ((6 - x) / 2) * exp (-x / 2)`.
  have hS1 : Filter.Tendsto
      (fun n : ℕ => ∑ b ∈ range (p n / 2 + 1),
        (-1 : ℝ) ^ b * (Nat.choose (p n - b) b : ℝ) * (DR (n - 1 - b) / DR (n - 1)))
      Filter.atTop (nhds (Real.exp (-(x / 2)))) := by
    apply tendsto_alt_choose_DR_ratio p (fun n => n - 1) (x / 2) (by linarith)
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have := hp n; omega
    · have h : Filter.Tendsto (fun n : ℕ => (n : ℝ) - 1) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      refine h.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [Nat.cast_sub hn, Nat.cast_one]
    · have h := hpx.div_const 2
      refine h.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [Nat.cast_sub hn, Nat.cast_one, div_div, mul_comm ((n : ℝ) - 1) 2]
  have hT2 : Filter.Tendsto
      (fun n : ℕ => if p n ≤ 2 * n - 4 then
        ((2 * n - 3 - p n : ℕ) : ℝ) / (2 * (n : ℝ) - 3) *
          (∑ b ∈ range (p n / 2 + 1),
            (-1 : ℝ) ^ b * (Nat.choose (p n - b) b : ℝ) * (DR (n - 2 - b) / DR (n - 2)))
        else 0)
      Filter.atTop (nhds (((2 - x) / 2) * Real.exp (-(x / 2)))) := by
    rcases lt_or_eq_of_le hx2 with hlt | rfl
    · -- Case `x < 2`: eventually `p n ≤ 2 * n - 4`.
      have hev : ∀ᶠ n in Filter.atTop, p n ≤ 2 * n - 4 := by
        have hlt' : ∀ᶠ n in Filter.atTop, (p n : ℝ) / ((n : ℝ) - 1) < (x + 2) / 2 :=
          hpx.eventually (gt_mem_nhds (by linarith))
        have hgap : (0 : ℝ) < (2 - x) / 2 := by linarith
        filter_upwards [hlt',
          (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4 / (2 - x) + 2)] with n h1 h2
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
          have : 0 < 4 / (2 - x) := by positivity
          linarith
        have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        have hp_lt : (p n : ℝ) < ((x + 2) / 2) * ((n : ℝ) - 1) := (div_lt_iff₀ hnm1).mp h1
        have h4 : ((x + 2) / 2) * ((n : ℝ) - 1) ≤ 2 * (n : ℝ) - 4 := by
          have : 4 ≤ ((n : ℝ) - 2) * (2 - x) := by
            have h2' : 4 / (2 - x) ≤ (n : ℝ) - 2 := by linarith
            exact (div_le_iff₀ (by linarith : (0 : ℝ) < 2 - x)).mp h2'
          nlinarith
        have hp_le : (p n : ℝ) ≤ 2 * (n : ℝ) - 4 := by linarith
        have hn4 : 4 ≤ 2 * n := by
          have : (2 : ℕ) ≤ n := by exact_mod_cast hn2
          omega
        have : (p n : ℝ) ≤ ((2 * n - 4 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hn4]; push_cast; exact hp_le
        exact_mod_cast this
      have hS2 : Filter.Tendsto
          (fun n : ℕ => ∑ b ∈ range (p n / 2 + 1),
            (-1 : ℝ) ^ b * (Nat.choose (p n - b) b : ℝ) * (DR (n - 2 - b) / DR (n - 2)))
          Filter.atTop (nhds (Real.exp (-(x / 2)))) := by
        apply tendsto_alt_choose_DR_ratio p (fun n => n - 2) (x / 2) (by linarith)
        · filter_upwards [hev, Filter.eventually_ge_atTop 2] with n h1 h2; omega
        · have h : Filter.Tendsto (fun n : ℕ => (n : ℝ) - 2) Filter.atTop Filter.atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          refine h.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 2] with n hn
          rw [Nat.cast_sub hn]; norm_num
        · have hratio : Filter.Tendsto (fun n : ℕ => ((n : ℝ) - 1) / (2 * ((n : ℝ) - 2)))
              Filter.atTop (nhds (1 / 2)) := by
            have h1 : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) + 1 / (2 * ((n : ℝ) - 2)))
                Filter.atTop (nhds (1 / 2 + 0)) :=
              tendsto_const_nhds.add
                (tendsto_const_nhds.div_atTop
                  ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
                    (by norm_num)))
            rw [add_zero] at h1
            refine h1.congr' ?_
            filter_upwards [Filter.eventually_ge_atTop 3] with n hn
            have hne : ((n : ℝ) - 2) ≠ 0 := by
              have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith
            field_simp [hne]; ring
          have hmul := hpx.mul hratio
          have hx2' : x * (1 / 2) = x / 2 := by ring
          rw [hx2'] at hmul
          refine hmul.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 3] with n hn
          have hnm1 : ((n : ℝ) - 1) ≠ 0 := by
            have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast
          field_simp [hnm1]
      have hcoef : Filter.Tendsto
          (fun n : ℕ => ((2 * n - 3 - p n : ℕ) : ℝ) / (2 * (n : ℝ) - 3))
          Filter.atTop (nhds ((2 - x) / 2)) := by
        have hratio : Filter.Tendsto (fun n : ℕ => ((n : ℝ) - 1) / (2 * (n : ℝ) - 3))
            Filter.atTop (nhds (1 / 2)) := by
          have h1 : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) + 1 / (2 * (2 * (n : ℝ) - 3)))
              Filter.atTop (nhds (1 / 2 + 0)) :=
            tendsto_const_nhds.add
              (tendsto_const_nhds.div_atTop
                (((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_add
                  tendsto_const_nhds).const_mul_atTop (by norm_num)))
          rw [add_zero] at h1
          refine h1.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 2] with n hn
          have hne : (2 * (n : ℝ) - 3) ≠ 0 := by
            have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          field_simp [hne]; ring
        have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - ((p n : ℝ) / ((n : ℝ) - 1)) *
            (((n : ℝ) - 1) / (2 * (n : ℝ) - 3))) Filter.atTop (nhds (1 - x * (1 / 2))) :=
          tendsto_const_nhds.sub (hpx.mul hratio)
        have hlim : (1 : ℝ) - x * (1 / 2) = (2 - x) / 2 := by ring
        rw [hlim] at h1
        refine h1.congr' ?_
        filter_upwards [hev, Filter.eventually_ge_atTop 2] with n h1' hn
        have hnm1 : ((n : ℝ) - 1) ≠ 0 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have h2n3 : (2 * (n : ℝ) - 3) ≠ 0 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        rw [Nat.cast_sub (by omega : p n ≤ 2 * n - 3), Nat.cast_sub (by omega : 3 ≤ 2 * n)]
        push_cast
        have h2n3' : (n : ℝ) * 2 - 3 ≠ 0 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        field_simp [hnm1, h2n3']
      refine (hcoef.mul hS2).congr' ?_
      filter_upwards [hev] with n h1'
      rw [ite_eq_left h1']
    · -- Case `x = 2`: coefficient tends to 0 and sum is bounded by `exp 1`.
      have hzero : ((2 - (2 : ℝ)) / 2) * Real.exp (-(2 / 2)) = 0 := by ring
      rw [hzero]
      have hbound_sum : ∀ n : ℕ, p n ≤ 2 * n - 4 →
          |∑ b ∈ range (p n / 2 + 1),
            (-1 : ℝ) ^ b * (Nat.choose (p n - b) b : ℝ) * (DR (n - 2 - b) / DR (n - 2))| ≤
          Real.exp 1 := by
        intro n hle
        have hsum1 : Summable (fun b : ℕ => (1 : ℝ) / (b.factorial : ℝ)) := by
          simpa using Real.summable_pow_div_factorial (1 : ℝ)
        have htsum : (∑' b : ℕ, (1 : ℝ) / (b.factorial : ℝ)) = Real.exp 1 := by
          have h := (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).tsum_eq
          simpa [Real.exp_eq_exp_ℝ] using h
        calc |∑ b ∈ range (p n / 2 + 1),
                (-1 : ℝ) ^ b * (Nat.choose (p n - b) b : ℝ) * (DR (n - 2 - b) / DR (n - 2))|
            ≤ ∑ b ∈ range (p n / 2 + 1),
                |(-1 : ℝ) ^ b * (Nat.choose (p n - b) b : ℝ) * (DR (n - 2 - b) / DR (n - 2))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ b ∈ range (p n / 2 + 1), (1 : ℝ) / (b.factorial : ℝ) :=
              Finset.sum_le_sum fun b _ =>
                abs_choose_mul_DR_div_le (p n) (n - 2) b (by omega)
          _ ≤ ∑' b : ℕ, (1 : ℝ) / (b.factorial : ℝ) :=
              hsum1.sum_le_tsum _ (fun b _ => by positivity)
          _ = Real.exp 1 := htsum
      have hcoef_zero : Filter.Tendsto
          (fun n : ℕ => (2 * (n : ℝ) - 2 - (p n : ℝ)) / (2 * (n : ℝ) - 3) * Real.exp 1)
          Filter.atTop (nhds 0) := by
        have hratio : Filter.Tendsto (fun n : ℕ => ((n : ℝ) - 1) / (2 * (n : ℝ) - 3))
            Filter.atTop (nhds (1 / 2)) := by
          have h1 : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) + 1 / (2 * (2 * (n : ℝ) - 3)))
              Filter.atTop (nhds (1 / 2 + 0)) :=
            tendsto_const_nhds.add
              (tendsto_const_nhds.div_atTop
                (((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_add
                  tendsto_const_nhds).const_mul_atTop (by norm_num)))
          rw [add_zero] at h1
          refine h1.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 2] with n hn
          have hne : (2 * (n : ℝ) - 3) ≠ 0 := by
            have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          field_simp [hne]; ring
        have h1 := ((tendsto_const_nhds (x := (2 : ℝ))).sub hpx).mul hratio |>.mul_const
          (Real.exp 1)
        have h0 : (2 - (2 : ℝ)) * (1 / 2) * Real.exp 1 = 0 := by ring
        rw [h0] at h1
        refine h1.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 2] with n hn
        have hnm1 : ((n : ℝ) - 1) ≠ 0 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have h2n3 : (2 * (n : ℝ) - 3) ≠ 0 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        field_simp [hnm1, h2n3]
      refine squeeze_zero_norm' ?_ hcoef_zero
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      rw [Real.norm_eq_abs]
      split_ifs with hle
      · rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith))]
        have h2n3 : (0 : ℝ) < 2 * (n : ℝ) - 3 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hle_num : ((2 * n - 3 - p n : ℕ) : ℝ) ≤ 2 * (n : ℝ) - 2 - (p n : ℝ) := by
          rw [Nat.cast_sub (by omega : p n ≤ 2 * n - 3), Nat.cast_sub (by omega : 3 ≤ 2 * n)]
          push_cast; linarith
        exact mul_le_mul (div_le_div_of_nonneg_right hle_num h2n3.le)
          (hbound_sum n hle) (abs_nonneg _) (div_nonneg (by
            have hpn : (p n : ℝ) ≤ 2 * (n : ℝ) - 2 := by
              have := hp n
              have h2 : 2 ≤ 2 * n := by omega
              have hcast : (p n : ℝ) ≤ ((2 * n - 2 : ℕ) : ℝ) := by exact_mod_cast this
              rw [Nat.cast_sub h2] at hcast; push_cast at hcast; exact hcast
            linarith) h2n3.le)
      · rw [abs_zero]
        have h2n3 : (0 : ℝ) < 2 * (n : ℝ) - 3 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hpn : (p n : ℝ) ≤ 2 * (n : ℝ) - 2 := by
          have := hp n
          have h2 : 2 ≤ 2 * n := by omega
          have hcast : (p n : ℝ) ≤ ((2 * n - 2 : ℕ) : ℝ) := by exact_mod_cast this
          rw [Nat.cast_sub h2] at hcast; push_cast at hcast; exact hcast
        exact mul_nonneg (div_nonneg (by linarith) h2n3.le) (Real.exp_pos 1).le
  have hnum : Filter.Tendsto
      (fun n : ℕ => (bubbleCount n (p n) : ℝ) / DR (n - 1))
      Filter.atTop (nhds (((6 - x) / 2) * Real.exp (-x / 2))) := by
    have hcomb := (hS1.const_mul 2).add hT2
    have hlim : 2 * Real.exp (-(x / 2)) + (2 - x) / 2 * Real.exp (-(x / 2)) =
        (6 - x) / 2 * Real.exp (-x / 2) := by
      have : -(x / 2) = -x / 2 := by ring
      rw [this]; ring
    rw [hlim] at hcomb
    refine hcomb.congr' ?_
    have hp_pos : ∀ᶠ n in Filter.atTop, 1 ≤ p n := by
      have hgt : ∀ᶠ n in Filter.atTop, x / 2 < (p n : ℝ) / ((n : ℝ) - 1) :=
        hpx.eventually (lt_mem_nhds (by linarith))
      filter_upwards [hgt,
        (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 / x + 2)] with n h1 h2
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
        have : 0 < 2 / x := by positivity
        linarith
      have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hp_gt : (x / 2) * ((n : ℝ) - 1) < (p n : ℝ) := (lt_div_iff₀ hnm1).mp h1
      have h1le : (1 : ℝ) ≤ (x / 2) * ((n : ℝ) - 1) := by
        have : 2 ≤ ((n : ℝ) - 2) * x := by
          have h2' : 2 / x ≤ (n : ℝ) - 2 := by linarith
          exact (div_le_iff₀ hx0).mp h2'
        nlinarith
      have h1lt : (1 : ℝ) < (p n : ℝ) := by linarith
      have : 1 ≤ p n := by
        by_contra h0
        have hp0 : p n = 0 := by omega
        rw [hp0, Nat.cast_zero] at h1lt; linarith
      exact this
    filter_upwards [hp_pos, Filter.eventually_ge_atTop 2] with n hp1 hn
    have hpn : p n ≤ 2 * n - 2 := hp n
    have hq := bubbleCount_eq_sum n (p n) hp1 (by omega)
    have hr := congrArg (Rat.cast (K := ℝ)) hq
    simp only [Rat.cast_natCast, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg,
      Rat.cast_one, Rat.cast_add, Rat.cast_ofNat,
      show ¬(p n = 2 * n) by omega, ite_false, ite_eq_left hpn, zero_add] at hr
    rw [hr]
    conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
    have hDR_rel : DR (n - 1) = (2 * (n : ℝ) - 3) * DR (n - 2) := by
      have h := DR_succ (n - 2)
      rw [show n - 2 + 1 = n - 1 by omega, Nat.cast_sub (by omega : 2 ≤ n)] at h
      push_cast at h; linarith
    have hDR1 : DR (n - 1) ≠ 0 := (DR_pos _).ne'
    have hDR2 : DR (n - 2) ≠ 0 := (DR_pos _).ne'
    have h2n3 : (2 * (n : ℝ) - 3) ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    by_cases h4 : p n ≤ 2 * n - 4
    · rw [ite_eq_left h4, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro b _
      simp only [ite_eq_left h4, ← DR_eq_cast_D]
      push_cast
      rw [← DR_eq_cast_D, hDR_rel]
      field_simp [hDR2, h2n3]
    · rw [ite_eq_right h4, add_zero, mul_sum]
      apply sum_congr rfl
      intro b _
      simp only [ite_eq_right h4, ← DR_eq_cast_D]
      ring
  -- Step 4: Divide numerator by denominator.
  have hden_ne : (4 - 2 * Real.exp (-1)) ≠ 0 := by
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hinv : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    linarith
  have hquot := hnum.div hden hden_ne
  have hlim_eq : ((6 - x) / 2 * Real.exp (-x / 2)) / (4 - 2 * Real.exp (-1)) =
      Real.exp 1 * (6 - x) / (2 * (4 * Real.exp 1 - 2)) * Real.exp (-x / 2) := by
    rw [Real.exp_neg]
    have hepos : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have h4e : 4 * Real.exp 1 - 2 ≠ 0 := by linarith [Real.exp_one_gt_d9]
    field_simp [hepos, h4e, hden_ne]
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hnm1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hDR1 : DR (n - 1) ≠ 0 := (DR_pos _).ne'
  dsimp only [Pi.div_apply]
  field_simp [hnm1, hDR1]

end

end MetaMathlibExt



