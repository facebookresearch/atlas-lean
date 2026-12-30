/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Combinatorics.Hall.Basic

@[expose] public section

section
namespace MathlibExt.Combinatorics.SimpleGraph.EdgeColoringWanted

/-!
# Edge coloring landmarks

Records Vizing and König edge-coloring theorems.
-/

/-- **Proper edge coloring.** Let $G$ be a simple graph on $V$. An edge labeling $C$ of $G$ with
colors in $K$ is a proper edge coloring when any two distinct edges of $G$ that share a vertex
receive different colors: whenever a vertex $v$ is adjacent to $w_1$ and to $w_2$ with
$w_1 \ne w_2$, the edges $v w_1$ and $v w_2$ have different colors under $C$. -/
def IsProperEdgeColoring {V K : Type*} {G : _root_.SimpleGraph V}
    (C : G.EdgeLabeling K) : Prop :=
  ∀ {v w₁ w₂ : V} (h₁ : G.Adj v w₁) (h₂ : G.Adj v w₂), w₁ ≠ w₂ →
    C ⟨Sym2.mk v w₁, G.mem_edgeSet.mpr h₁⟩ ≠ C ⟨Sym2.mk v w₂, G.mem_edgeSet.mpr h₂⟩

-- Count the edges whose chosen endpoint lies in a given set of vertices.
private lemma card_regular_preimage {E V : Type*} [Fintype E] [DecidableEq V]
    (p : E → V) {d : ℕ} (h : ∀ v, (Finset.univ.filter fun e => p e = v).card = d)
    (S : Finset V) : (Finset.univ.filter fun e => p e ∈ S).card = S.card * d := by
  rw [← Finset.sum_card_fiberwise_eq_card_filter]
  exact Finset.sum_const_nat fun v _ => h v

/-- König's line coloring, regular multigraph case: a `d`-regular bipartite
multigraph (given by endpoint projections) is `d`-edge-colorable. The proof
extracts a perfect matching by Hall's theorem and inducts. Shared API also
used by the multigraph Galvin development. -/
theorem multigraph_regular_color.{u, v} (d : ℕ) (A B : Type u) (E : Type v)
    [Finite A] [DecidableEq A] [Finite B] [DecidableEq B]
    [Fintype E]
    (l : E → A) (r : E → B)
    (hL : ∀ a, (Finset.univ.filter (fun e => l e = a)).card = d)
    (hR : ∀ b, (Finset.univ.filter (fun e => r e = b)).card = d) :
    ∃ C : E → Fin d,
      (∀ e₁ e₂, l e₁ = l e₂ → C e₁ = C e₂ → e₁ = e₂) ∧
      (∀ e₁ e₂, r e₁ = r e₂ → C e₁ = C e₂ → e₁ = e₂) := by
  classical
  induction d generalizing A B E l r with
  | zero =>
    have hEmpty : IsEmpty E := by
      constructor
      intro e
      have hmem : e ∈ Finset.univ.filter (fun e' : E => l e' = l e) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩
      have hempty : Finset.univ.filter (fun e' : E => l e' = l e) = ∅ :=
        Finset.card_eq_zero.mp (hL (l e))
      rw [hempty] at hmem
      exact Finset.notMem_empty e hmem
    exact ⟨fun e => (hEmpty.false e).elim, fun e₁ => (hEmpty.false e₁).elim,
      fun e₁ => (hEmpty.false e₁).elim⟩
  | succ d ih =>
    classical
    have := Fintype.ofFinite A
    have := Fintype.ofFinite B
    -- Hall condition
    have hall : ∀ S : Finset A, S.card ≤
        (S.biUnion (fun a => (Finset.univ.filter (fun e : E => l e = a)).image r)).card := by
      intro S
      -- Every edge out of S ends in its neighborhood. Count both preimages.
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos d)
      rw [← card_regular_preimage l hL, ← card_regular_preimage r hR]
      apply Finset.card_le_card
      intro e he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ?_⟩
      exact ⟨l e, (Finset.mem_filter.mp he).2, Finset.mem_image.mpr
        ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩
    -- matching
    obtain ⟨f, hf_inj, hf_ex⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective
        (fun a => (Finset.univ.filter (fun e : E => l e = a)).image r)).mp hall
    have hex : ∀ a, ∃ e : E, l e = a ∧ r e = f a := by
      intro a
      have hmem := hf_ex a
      rw [Finset.mem_image] at hmem
      obtain ⟨e, he_mem, he_eq⟩ := hmem
      exact ⟨e, (Finset.mem_filter.mp he_mem).2, he_eq⟩
    choose pick hpickL hpickR using hex
    have hpick_inj : Function.Injective pick := by
      intro a₁ a₂ h
      have h1 := hpickL a₁
      have h2 := hpickL a₂
      rw [h] at h1
      exact h1.symm.trans h2
    -- card equality and bijectivity
    have hcard_eq : Fintype.card A = Fintype.card B := by
      apply Nat.mul_right_cancel (Nat.succ_pos d)
      calc
        _ = Fintype.card E := by simpa using (card_regular_preimage l hL Finset.univ).symm
        _ = _ := by simpa using card_regular_preimage r hR Finset.univ
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩
    let fEquiv := Equiv.ofBijective f hf_bij
    have hfEq : ∀ a, fEquiv a = f a := fun a => rfl
    -- remainder type
    let E' := {e : E // e ∉ Set.range pick}
    let l' : E' → A := fun e' => l e'.val
    let r' : E' → B := fun e' => r e'.val
    have hL' : ∀ a, (Finset.univ.filter (fun e' : E' => l' e' = a)).card = d := by
      intro a
      have hmem : pick a ∈ Finset.univ.filter (fun e : E => l e = a) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpickL a⟩
      have herase : ((Finset.univ.filter (fun e : E => l e = a)).erase (pick a)).card = d := by
        rw [Finset.card_erase_of_mem hmem, hL a, Nat.add_sub_cancel]
      have hbij := Finset.card_bij (s := Finset.univ.filter (fun e' : E' => l' e' = a))
        (t := (Finset.univ.filter (fun e : E => l e = a)).erase (pick a))
        (i := fun (e' : E') _ => e'.val)
        (by
          intro e' he'
          have hla : l e'.val = a := (Finset.mem_filter.mp he').2
          have hne : e'.val ≠ pick a := fun hcon => e'.prop ⟨a, hcon.symm⟩
          rw [Finset.mem_erase]
          exact ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hla⟩⟩)
        (by intro e₁ _ e₂ _ h; exact Subtype.ext h)
        (by
          intro e he
          rw [Finset.mem_erase] at he
          obtain ⟨hne, hmemF⟩ := he
          have hla : l e = a := (Finset.mem_filter.mp hmemF).2
          have hnr : e ∉ Set.range pick := by
            rintro ⟨a', ha'⟩
            have haa2 : a' = a := by rw [← hpickL a', ha', hla]
            subst haa2
            exact hne ha'.symm
          exact ⟨⟨e, hnr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hla⟩, rfl⟩)
      calc (Finset.univ.filter (fun e' : E' => l' e' = a)).card
          = ((Finset.univ.filter (fun e : E => l e = a)).erase (pick a)).card := hbij
        _ = d := herase
    have hR' : ∀ b, (Finset.univ.filter (fun e' : E' => r' e' = b)).card = d := by
      intro b
      let a₀ := fEquiv.symm b
      have hf0 : f a₀ = b := by simp [a₀, ← hfEq, Equiv.apply_symm_apply fEquiv b]
      have hmem : pick a₀ ∈ Finset.univ.filter (fun e : E => r e = b) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (hpickR a₀).trans hf0⟩
      have herase : ((Finset.univ.filter (fun e : E => r e = b)).erase (pick a₀)).card = d := by
        rw [Finset.card_erase_of_mem hmem, hR b, Nat.add_sub_cancel]
      have hbij := Finset.card_bij (s := Finset.univ.filter (fun e' : E' => r' e' = b))
        (t := (Finset.univ.filter (fun e : E => r e = b)).erase (pick a₀))
        (i := fun (e' : E') _ => e'.val)
        (by
          intro e' he'
          have hrb : r e'.val = b := (Finset.mem_filter.mp he').2
          have hne : e'.val ≠ pick a₀ := fun hcon => e'.prop ⟨a₀, hcon.symm⟩
          rw [Finset.mem_erase]
          exact ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrb⟩⟩)
        (by intro e₁ _ e₂ _ h; exact Subtype.ext h)
        (by
          intro e he
          rw [Finset.mem_erase] at he
          obtain ⟨hne, hmemF⟩ := he
          have hrb : r e = b := (Finset.mem_filter.mp hmemF).2
          have hnr : e ∉ Set.range pick := by
            rintro ⟨a', ha'⟩
            have hfa : f a' = b := by rw [← hpickR a', ha', hrb]
            have haa : a' = a₀ := hf_inj (hfa.trans hf0.symm)
            subst haa
            exact hne ha'.symm
          exact ⟨⟨e, hnr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrb⟩, rfl⟩)
      calc (Finset.univ.filter (fun e' : E' => r' e' = b)).card
          = ((Finset.univ.filter (fun e : E => r e = b)).erase (pick a₀)).card := hbij
        _ = d := herase
    obtain ⟨C', hC'L, hC'R⟩ := ih A B E' l' r' hL' hR'
    -- assemble colors
    have hdec : ∀ e : E, Decidable (e ∈ Set.range pick) := fun e => Classical.dec _
    let C : E → Fin (d + 1) := fun e =>
      if h : e ∈ Set.range pick then 0 else (C' ⟨e, h⟩).succ
    refine ⟨C, ?_, ?_⟩
    · intro e₁ e₂ hle hce
      simp only [C] at hce
      by_cases h1 : e₁ ∈ Set.range pick <;> by_cases h2 : e₂ ∈ Set.range pick
      · obtain ⟨a₁, ha₁⟩ := h1
        obtain ⟨a₂, ha₂⟩ := h2
        have hll : l (pick a₁) = l (pick a₂) := by rw [ha₁, ha₂, hle]
        rw [hpickL a₁, hpickL a₂] at hll
        rw [hll] at ha₁
        exact ha₁.symm.trans ha₂
      · rw [dite_eq_left h1, dite_eq_right h2] at hce
        exact (Fin.succ_ne_zero _ hce.symm).elim
      · rw [dite_eq_right h1, dite_eq_left h2] at hce
        exact (Fin.succ_ne_zero _ hce).elim
      · rw [dite_eq_right h1, dite_eq_right h2] at hce
        have hcs : C' ⟨e₁, h1⟩ = C' ⟨e₂, h2⟩ := Fin.succ_inj.mp hce
        have hl' : l' ⟨e₁, h1⟩ = l' ⟨e₂, h2⟩ := hle
        have hsub := hC'L _ _ hl' hcs
        exact congrArg Subtype.val hsub
    · intro e₁ e₂ hre hce
      simp only [C] at hce
      by_cases h1 : e₁ ∈ Set.range pick <;> by_cases h2 : e₂ ∈ Set.range pick
      · obtain ⟨a₁, ha₁⟩ := h1
        obtain ⟨a₂, ha₂⟩ := h2
        have hrr : r (pick a₁) = r (pick a₂) := by rw [ha₁, ha₂, hre]
        rw [hpickR a₁, hpickR a₂] at hrr
        have haa : a₁ = a₂ := hf_inj hrr
        rw [haa] at ha₁
        exact ha₁.symm.trans ha₂
      · rw [dite_eq_left h1, dite_eq_right h2] at hce
        exact (Fin.succ_ne_zero _ hce.symm).elim
      · rw [dite_eq_right h1, dite_eq_left h2] at hce
        exact (Fin.succ_ne_zero _ hce).elim
      · rw [dite_eq_right h1, dite_eq_right h2] at hce
        have hcs : C' ⟨e₁, h1⟩ = C' ⟨e₂, h2⟩ := Fin.succ_inj.mp hce
        have hr' : r' ⟨e₁, h1⟩ = r' ⟨e₂, h2⟩ := hre
        have hsub := hC'R _ _ hr' hcs
        exact congrArg Subtype.val hsub

-- Each original edge uses one of the d slots on this side of the graph.
private lemma card_stubs {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (p : E → V) {d : ℕ} (h : ∀ v, (Finset.univ.filter fun e => p e = v).card ≤ d) :
    Fintype.card (Σ v, Fin (d - (Finset.univ.filter fun e => p e = v).card)) =
      Fintype.card V * d - Fintype.card E := by
  simp only [Fintype.card_sigma, Fintype.card_fin]
  rw [Finset.sum_tsub_distrib _ (f := fun _ => d) (fun v _ => h v),
    Finset.sum_card_fiberwise_eq_card_filter]
  simp

/-- König's line coloring, bounded-degree multigraph case: a bipartite
multigraph of maximum degree at most `d` is `d`-edge-colorable. The proof
pads both sides with dummy edges to reach the regular case. Shared API also
used by the multigraph Galvin development. -/
theorem multigraph_bounded_color.{u, v} (d : ℕ) (A B : Type u) (E : Type v)
    [Finite A] [DecidableEq A] [Finite B] [DecidableEq B]
    [Fintype E]
    (l : E → A) (r : E → B)
    (hL : ∀ a, (Finset.univ.filter (fun e => l e = a)).card ≤ d)
    (hR : ∀ b, (Finset.univ.filter (fun e => r e = b)).card ≤ d) :
    ∃ C : E → Fin d,
      (∀ e₁ e₂, l e₁ = l e₂ → C e₁ = C e₂ → e₁ = e₂) ∧
      (∀ e₁ e₂, r e₁ = r e₂ → C e₁ = C e₂ → e₁ = e₂) := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  let lEmb : E → A ⊕ B := Sum.inl ∘ l
  let rEmb : E → B ⊕ A := Sum.inl ∘ r
  let degL : A ⊕ B → ℕ := fun x => (Finset.univ.filter (fun e : E => lEmb e = x)).card
  let degR : B ⊕ A → ℕ := fun y => (Finset.univ.filter (fun e : E => rEmb e = y)).card
  have hdegL_le : ∀ x, degL x ≤ d := by
    rintro (a | b) <;> simp [degL, lEmb, hL]
  have hdegR_le : ∀ y, degR y ≤ d := by
    rintro (b | a) <;> simp [degR, rEmb, hR]
  let Lstub := Sigma (fun x : A ⊕ B => Fin (d - degL x))
  let Rstub := Sigma (fun y : B ⊕ A => Fin (d - degR y))
  have hcard_eq : Fintype.card Lstub = Fintype.card Rstub := by
    calc
      _ = Fintype.card (A ⊕ B) * d - Fintype.card E := card_stubs lEmb hdegL_le
      _ = Fintype.card (B ⊕ A) * d - Fintype.card E := by
        rw [Fintype.card_sum, Fintype.card_sum, Nat.add_comm]
      _ = _ := (card_stubs rEmb hdegR_le).symm
  let equiv := Fintype.equivOfCardEq hcard_eq
  let E2 := E ⊕ Lstub
  let l2 : E2 → A ⊕ B := Sum.elim lEmb (fun s => s.1)
  let r2 : E2 → B ⊕ A := Sum.elim rEmb (fun s => (equiv s).1)
  have hregL : ∀ x : A ⊕ B, (Finset.univ.filter (fun e' : E2 => l2 e' = x)).card = d := by
    intro x
    have hconv : (Finset.univ.filter (fun e' : E2 => l2 e' = x)).card =
        Fintype.card {e' : E2 // l2 e' = x} := by
      have h := Fintype.card_ofFinset
        (s := Finset.univ.filter (fun e' : E2 => l2 e' = x))
        (p := {e' | l2 e' = x}) (by intro e'; simp)
      exact h.symm
    rw [hconv]
    have hequiv : {e' : E2 // l2 e' = x} ≃ {e : E // lEmb e = x} ⊕ {s : Lstub // s.1 = x} :=
      Equiv.subtypeSum
    have hleft : Fintype.card {e : E // lEmb e = x} = degL x := by
      have h := Fintype.card_ofFinset
        (s := Finset.univ.filter (fun e : E => lEmb e = x))
        (p := {e | lEmb e = x}) (by intro e; simp)
      change Fintype.card ↥{e | lEmb e = x} = degL x
      have hdeg : degL x = (Finset.univ.filter (fun e : E => lEmb e = x)).card := rfl
      rw [hdeg, ← h]
    have hright : Fintype.card {s : Lstub // s.1 = x} = d - degL x := by
      have he2 : {s : Lstub // s.1 = x} ≃ Fin (d - degL x) := Equiv.sigmaSubtype x
      rw [Fintype.card_congr he2, Fintype.card_fin]
    calc Fintype.card {e' : E2 // l2 e' = x}
        = Fintype.card ({e : E // lEmb e = x} ⊕ {s : Lstub // s.1 = x}) :=
          Fintype.card_congr hequiv
      _ = Fintype.card {e : E // lEmb e = x} + Fintype.card {s : Lstub // s.1 = x} :=
          Fintype.card_sum
      _ = degL x + (d - degL x) := by rw [hleft, hright]
      _ = d := Nat.add_sub_cancel' (hdegL_le x)
  have hregR : ∀ y : B ⊕ A, (Finset.univ.filter (fun e' : E2 => r2 e' = y)).card = d := by
    intro y
    have hconv : (Finset.univ.filter (fun e' : E2 => r2 e' = y)).card =
        Fintype.card {e' : E2 // r2 e' = y} := by
      have h := Fintype.card_ofFinset
        (s := Finset.univ.filter (fun e' : E2 => r2 e' = y))
        (p := {e' | r2 e' = y}) (by intro e'; simp)
      exact h.symm
    rw [hconv]
    have hequiv : {e' : E2 // r2 e' = y} ≃ {e : E // rEmb e = y} ⊕ {s : Lstub // (equiv s).1 = y} :=
      Equiv.subtypeSum
    have hleft : Fintype.card {e : E // rEmb e = y} = degR y := by
      have h := Fintype.card_ofFinset
        (s := Finset.univ.filter (fun e : E => rEmb e = y))
        (p := {e | rEmb e = y}) (by intro e; simp)
      change Fintype.card ↥{e | rEmb e = y} = degR y
      have hdeg : degR y = (Finset.univ.filter (fun e : E => rEmb e = y)).card := rfl
      rw [hdeg, ← h]
    have hright : Fintype.card {s : Lstub // (equiv s).1 = y} = d - degR y := by
      have he2 : {s : Lstub // (equiv s).1 = y} ≃ {t : Rstub // t.1 = y} :=
        equiv.subtypeEquiv (fun s => Iff.rfl)
      have he3 : {t : Rstub // t.1 = y} ≃ Fin (d - degR y) := Equiv.sigmaSubtype y
      rw [Fintype.card_congr he2, Fintype.card_congr he3, Fintype.card_fin]
    calc Fintype.card {e' : E2 // r2 e' = y}
        = Fintype.card ({e : E // rEmb e = y} ⊕ {s : Lstub // (equiv s).1 = y}) :=
          Fintype.card_congr hequiv
      _ = Fintype.card {e : E // rEmb e = y} + Fintype.card {s : Lstub // (equiv s).1 = y} :=
          Fintype.card_sum
      _ = degR y + (d - degR y) := by rw [hleft, hright]
      _ = d := Nat.add_sub_cancel' (hdegR_le y)
  obtain ⟨C2, hC2L, hC2R⟩ := multigraph_regular_color d (A ⊕ B) (B ⊕ A) E2 l2 r2 hregL hregR
  refine ⟨fun e => C2 (Sum.inl e), ?_, ?_⟩
  · intro e₁ e₂ hle hce
    have hll : l2 (Sum.inl e₁ : E2) = l2 (Sum.inl e₂ : E2) := by
      change lEmb e₁ = lEmb e₂
      simp [lEmb, hle]
    have hsub := hC2L _ _ hll hce
    exact Sum.inl_injective hsub
  · intro e₁ e₂ hre hce
    have hrr : r2 (Sum.inl e₁ : E2) = r2 (Sum.inl e₂ : E2) := by
      change rEmb e₁ = rEmb e₂
      simp [rEmb, hre]
    have hsub := hC2R _ _ hrr hce
    exact Sum.inl_injective hsub

-- The edges assigned to v inject into the edges incident to v, for either endpoint choice.
private lemma card_endpoint_fiber_le_maxDegree {V : Type*} (G : _root_.SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (p : G.edgeSet → V)
    (hp : ∀ e, p e ∈ e.val) (v : V) :
    (Finset.univ.filter fun e => p e = v).card ≤ G.maxDegree := by
  refine le_trans ?_ (G.degree_le_maxDegree v)
  rw [← G.card_incidenceFinset_eq_degree v]
  refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro e he
  exact SimpleGraph.mem_incidenceFinset.mpr ⟨e.prop, (Finset.mem_filter.mp he).2 ▸ hp e⟩

/--
**König's line coloring theorem.** Every finite bipartite simple graph $G$ has a proper edge
coloring with $\Delta(G)$ colors, where $\Delta(G)$ is the maximum degree of $G$.

Since every proper edge coloring of $G$ needs at least $\Delta(G)$ colors, the edge chromatic
number of $G$ equals $\Delta(G)$.

Proves `Wanted` entry `konig_line_coloring`.

Source: D. Konig, Theorie der endlichen und unendlichen Graphen, Akademische Verlagsgesellschaft
(1936).
-/
theorem konig_line_coloring :
    ∀ {V : Type*} (G : _root_.SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      G.IsBipartite → ∃ C : G.EdgeLabeling (Fin G.maxDegree), IsProperEdgeColoring C := by
  intro V G _ _ hb
  obtain ⟨s, t, hst⟩ := SimpleGraph.IsBipartite.exists_isBipartiteWith hb
  classical
  have hor : ∀ e : ↥G.edgeSet, ∃ a b, a ∈ s ∧ b ∈ t ∧ Sym2.mk a b = e.val := by
    intro e
    obtain ⟨v, hv⟩ := e
    induction v using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := G.mem_edgeSet.mp hv
      rcases hst.mem_of_adj hadj with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨a, b, ha, hb, rfl⟩
      · exact ⟨b, a, hb, ha, Sym2.eq_swap⟩
  choose l r hls hrt hsym using hor
  obtain ⟨C, hCL, hCR⟩ := multigraph_bounded_color G.maxDegree V V ↥G.edgeSet l r
    (card_endpoint_fiber_le_maxDegree G l fun e => by rw [← hsym e]; exact Sym2.mem_mk_left ..)
    (card_endpoint_fiber_le_maxDegree G r fun e => by rw [← hsym e]; exact Sym2.mem_mk_right ..)
  refine ⟨fun e => C ⟨e.val, e.prop⟩, ?_⟩
  intro v w₁ w₂ h₁ h₂ hne hcon
  let e1 : ↥G.edgeSet := ⟨Sym2.mk v w₁, G.mem_edgeSet.mpr h₁⟩
  let e2 : ↥G.edgeSet := ⟨Sym2.mk v w₂, G.mem_edgeSet.mpr h₂⟩
  have hCe : C e1 = C e2 := hcon
  have hmem1 : Sym2.mk (l e1) (r e1) = Sym2.mk v w₁ := by
    have h := hsym e1
    change Sym2.mk (l e1) (r e1) = Sym2.mk v w₁
    exact h.trans rfl
  have hmem2 : Sym2.mk (l e2) (r e2) = Sym2.mk v w₂ := by
    have h := hsym e2
    change Sym2.mk (l e2) (r e2) = Sym2.mk v w₂
    exact h.trans rfl
  have hvst : v ∈ s ∨ v ∈ t := by
    rcases hst.mem_of_adj h₁ with ⟨hvs, _⟩ | ⟨hvt, _⟩
    · exact Or.inl hvs
    · exact Or.inr hvt
  rcases hvst with hvs | hvt
  · have hl1 : l e1 = v := by
      have hiff := Sym2.mk_eq_mk_iff (p := (l e1, r e1)) (q := (v, w₁))
      simp only at hiff
      have heq : (Sym2.mk (l e1) (r e1) : Sym2 V) = Sym2.mk v w₁ := hmem1
      -- rewrite via Prod.mk eta to apply iff
      have heq2 : (s((l e1, r e1).1, (l e1, r e1).2) : Sym2 V) = s((v, w₁).1, (v, w₁).2) := heq
      rcases hiff.mp heq2 with h | h
      · have := congrArg Prod.fst h
        simpa using this
      · have hr_eq : r e1 = v := by
          have := congrArg Prod.snd h
          simpa using this
        exfalso
        have hvt : v ∈ t := hr_eq ▸ hrt e1
        exact (Disjoint.ne_of_mem hst.disjoint hvs hvt) rfl
    have hl2 : l e2 = v := by
      have hiff := Sym2.mk_eq_mk_iff (p := (l e2, r e2)) (q := (v, w₂))
      simp only at hiff
      have heq : (Sym2.mk (l e2) (r e2) : Sym2 V) = Sym2.mk v w₂ := hmem2
      have heq2 : (s((l e2, r e2).1, (l e2, r e2).2) : Sym2 V) = s((v, w₂).1, (v, w₂).2) := heq
      rcases hiff.mp heq2 with h | h
      · have := congrArg Prod.fst h
        simpa using this
      · have hr_eq : r e2 = v := by
          have := congrArg Prod.snd h
          simpa using this
        exfalso
        have hvt : v ∈ t := hr_eq ▸ hrt e2
        exact (Disjoint.ne_of_mem hst.disjoint hvs hvt) rfl
    have heq : e1 = e2 := hCL e1 e2 (hl1.trans hl2.symm) hCe
    have hS : (Sym2.mk v w₁ : Sym2 V) = Sym2.mk v w₂ := congrArg Subtype.val heq
    have hiff := Sym2.mk_eq_mk_iff (p := (v, w₁)) (q := (v, w₂))
    simp only at hiff
    have heq2 : (s((v, w₁).1, (v, w₁).2) : Sym2 V) = s((v, w₂).1, (v, w₂).2) := hS
    rcases hiff.mp heq2 with h | h
    · have hw : w₁ = w₂ := by
        have := congrArg Prod.snd h
        simpa using this
      exact hne hw
    · have hvw2 : v = w₂ := by
        have := congrArg Prod.fst h
        simpa using this
      have hvw1 : w₁ = v := by
        have := congrArg Prod.snd h
        simpa using this
      have hloop : G.Adj v v := hvw2 ▸ h₂
      exact (G.loopless.irrefl v) hloop
  · have hr1 : r e1 = v := by
      have hiff := Sym2.mk_eq_mk_iff (p := (l e1, r e1)) (q := (v, w₁))
      simp only at hiff
      have heq : (Sym2.mk (l e1) (r e1) : Sym2 V) = Sym2.mk v w₁ := hmem1
      have heq2 : (s((l e1, r e1).1, (l e1, r e1).2) : Sym2 V) = s((v, w₁).1, (v, w₁).2) := heq
      rcases hiff.mp heq2 with h | h
      · have hl_eq : l e1 = v := by
          have := congrArg Prod.fst h
          simpa using this
        exfalso
        have hvs2 : v ∈ s := hl_eq ▸ hls e1
        exact (Disjoint.ne_of_mem hst.disjoint hvs2 hvt) rfl
      · have := congrArg Prod.snd h
        simpa using this
    have hr2 : r e2 = v := by
      have hiff := Sym2.mk_eq_mk_iff (p := (l e2, r e2)) (q := (v, w₂))
      simp only at hiff
      have heq : (Sym2.mk (l e2) (r e2) : Sym2 V) = Sym2.mk v w₂ := hmem2
      have heq2 : (s((l e2, r e2).1, (l e2, r e2).2) : Sym2 V) = s((v, w₂).1, (v, w₂).2) := heq
      rcases hiff.mp heq2 with h | h
      · have hl_eq : l e2 = v := by
          have := congrArg Prod.fst h
          simpa using this
        exfalso
        have hvs3 : v ∈ s := hl_eq ▸ hls e2
        exact (Disjoint.ne_of_mem hst.disjoint hvs3 hvt) rfl
      · have := congrArg Prod.snd h
        simpa using this
    have heq : e1 = e2 := hCR e1 e2 (hr1.trans hr2.symm) hCe
    have hS : (Sym2.mk v w₁ : Sym2 V) = Sym2.mk v w₂ := congrArg Subtype.val heq
    have hiff := Sym2.mk_eq_mk_iff (p := (v, w₁)) (q := (v, w₂))
    simp only at hiff
    have heq2 : (s((v, w₁).1, (v, w₁).2) : Sym2 V) = s((v, w₂).1, (v, w₂).2) := hS
    rcases hiff.mp heq2 with h | h
    · have hw : w₁ = w₂ := by
        have := congrArg Prod.snd h
        simpa using this
      exact hne hw
    · have hvw2 : v = w₂ := by
        have := congrArg Prod.fst h
        simpa using this
      have hloop : G.Adj v v := hvw2 ▸ h₂
      exact (G.loopless.irrefl v) hloop

/-- **Proper coloring of unordered pairs.** Let $G$ be a simple graph on $V$. A map $c$ that
assigns a color in $K$ to every unordered pair of elements of $V$ is a proper coloring of
unordered pairs for $G$ when, for all vertices $x, y, z$ such that $x$ is adjacent to both $y$ and
$z$ and $y \ne z$, the pairs $\{x, y\}$ and $\{x, z\}$ receive different colors under $c$.

Only pairs that are edges of $G$ are constrained, so the same map $c$ can be compared across
different graphs on $V$. -/
def IsProperSym2Coloring {V K : Type*} (G : _root_.SimpleGraph V)
    (c : Sym2 V → K) : Prop :=
  ∀ {x y z : V}, G.Adj x y → G.Adj x z → y ≠ z →
    c (Sym2.mk x y) ≠ c (Sym2.mk x z)

/-- **Proper colorings of unordered pairs restrict to proper edge colorings.** Let $G$ be a
simple graph on $V$ and let $c$ assign a color in $K$ to every unordered pair of elements of $V$.
If $c$ is a proper coloring of unordered pairs for $G$, then the edge labeling of $G$ that gives
each edge $e$ the color $c(e)$ is a proper edge coloring of $G$. -/
theorem isProperEdgeColoring_of_isProperSym2Coloring {V K : Type*}
    {G : _root_.SimpleGraph V} {c : Sym2 V → K}
    (hc : IsProperSym2Coloring G c) :
    IsProperEdgeColoring (fun e : G.edgeSet => c e.val) := by
  intro v w₁ w₂ h₁ h₂ hne
  exact hc h₁ h₂ hne

/-- **Proper colorings of unordered pairs pass to subgraphs.** Let $G$ and $H$ be simple graphs
on $V$ such that every edge of $H$ is an edge of $G$. If a map $c$ from unordered pairs of
elements of $V$ to $K$ is a proper coloring of unordered pairs for $G$, then it is also a proper
coloring of unordered pairs for $H$. -/
theorem IsProperSym2Coloring.mono {V K : Type*}
    {G H : _root_.SimpleGraph V}
    {c : Sym2 V → K} (hc : IsProperSym2Coloring G c) (hle : H ≤ G) :
    IsProperSym2Coloring H c := by
  intro x y z h1 h2 hne
  exact hc (hle h1) (hle h2) hne


end MathlibExt.Combinatorics.SimpleGraph.EdgeColoringWanted
