/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumUltrametricTreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.KFacilityLocationMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# MINIMUM ULTRAMETRIC TREE belongs to NP

`minimumUltrametricTree_mem_NP`: the decision problem `minimumUltrametricTreeDec` belongs to
`Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumUltrametricTree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)

/-! ### Laminar families -/

section Laminar

variable {α : Type}

/-- In a nonempty chain of finite sets, one member is contained in all the others. -/
private theorem exists_least {F : Finset (Finset α)} (hne : F.Nonempty)
    (hc : ∀ C ∈ F, ∀ D ∈ F, C ⊆ D ∨ D ⊆ C) : ∃ M ∈ F, ∀ D ∈ F, M ⊆ D := by
  obtain ⟨M, hM, hmin⟩ := F.exists_min_image Finset.card hne
  refine ⟨M, hM, fun D hD => ?_⟩
  rcases hc M hM D hD with h | h
  · exact h
  · rw [Finset.eq_of_subset_of_card_le h (hmin D hD)]

/-- Two members of a laminar family sharing an element are nested. -/
private theorem chain_of_mem {F : Finset (Finset α)}
    (hlam : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) {A B : Finset α} (hA : A ∈ F)
    (hB : B ∈ F) {x : α} (hxA : x ∈ A) (hxB : x ∈ B) : A ⊆ B ∨ B ⊆ A := by
  rcases hlam A hA B hB with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (Finset.disjoint_left.1 h hxA hxB).elim

variable [DecidableEq α]

open Classical in
/-- The least member of `F` strictly containing `C`, when there is one. -/
private noncomputable def above (F : Finset (Finset α)) (C : Finset α) : Finset α :=
  if h : ∃ M ∈ F.filter (C ⊂ ·), ∀ D ∈ F.filter (C ⊂ ·), M ⊆ D then h.choose else C

private theorem above_spec {F : Finset (Finset α)} {C : Finset α}
    (hlam : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) (hC : C.Nonempty)
    {D₀ : Finset α} (hD₀ : D₀ ∈ F) (hCD₀ : C ⊂ D₀) :
    above F C ∈ F ∧ C ⊂ above F C ∧ ∀ D ∈ F, C ⊂ D → above F C ⊆ D := by
  obtain ⟨x, hx⟩ := hC
  have h : ∃ M ∈ F.filter (C ⊂ ·), ∀ D ∈ F.filter (C ⊂ ·), M ⊆ D := by
    refine exists_least ⟨D₀, Finset.mem_filter.2 ⟨hD₀, hCD₀⟩⟩ fun A hA B hB => ?_
    rw [Finset.mem_filter] at hA hB
    exact chain_of_mem hlam hA.1 hB.1 (hA.2.subset hx) (hB.2.subset hx)
  rw [above, dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨hm, hl⟩ := h.choose_spec
  rw [Finset.mem_filter] at hm
  exact ⟨hm.1, hm.2, fun D hD hCD => hl D (Finset.mem_filter.2 ⟨hD, hCD⟩)⟩

end Laminar

/-- A laminar family of nonempty subsets of `Fin n` has at most `n * (n + 1)` members. -/
-- A member of the family is determined by any one of its elements and its size.
private theorem card_laminar_le {n : ℕ} {F : Finset (Finset (Fin n))}
    (hne : ∀ C ∈ F, C.Nonempty)
    (hlam : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) : F.card ≤ n * (n + 1) := by
  classical
  let f : Finset (Fin n) → ℕ × ℕ := fun C =>
    if h : C.Nonempty then (h.choose.val, C.card) else (0, 0)
  have hmaps : Set.MapsTo f F
      ((Finset.range n ×ˢ Finset.range (n + 1) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro C hC
    have h := hne C (Finset.mem_coe.1 hC)
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    simp only [f, h, ↓reduceDIte]
    exact ⟨h.choose.isLt, Nat.lt_succ_of_le (by simpa using C.card_le_univ)⟩
  have hinj : Set.InjOn f F := by
    intro C hC D hD he
    have hC' := hne C (Finset.mem_coe.1 hC)
    have hD' := hne D (Finset.mem_coe.1 hD)
    simp only [f, hC', hD', ↓reduceDIte, Prod.mk.injEq] at he
    have hx : hC'.choose = hD'.choose := Fin.ext he.1
    have hxD : hC'.choose ∈ D := hx ▸ hD'.choose_spec
    rcases chain_of_mem hlam (Finset.mem_coe.1 hC) (Finset.mem_coe.1 hD) hC'.choose_spec hxD
      with h | h
    · exact Finset.eq_of_subset_of_card_le h he.2.symm.le
    · exact (Finset.eq_of_subset_of_card_le h he.2.le).symm
  exact (Finset.card_le_card_of_injOn f hmaps hinj).trans (by simp)

/-! ### The check on decoded data -/

/-- A record: a cluster, listed by its leaves, and its date. -/
private abbrev Rec := List ℕ × ℕ

/-- A certificate `(N, X, R, E)`: the number `N` of species, the species `X` in increasing
order, the records `R` of the clusters, and a list `E` with one entry per record. For a non-root
record (one not listing every species), its entry is twice the weight of the tree edge above it:
the date of its parent minus its own date. For a root record (one listing every species), its
entry is a placeholder, counted in the sum of `E` but constrained by no parent equation. -/
private abbrev Certificate := ℕ × List ℕ × List Rec × List ℕ

/-- Every entry of `a` occurs in `b`. -/
private def incl (a b : List ℕ) : Bool := a.all fun x => b.any fun y => decide (x = y)

/-- No entry of `a` occurs in `b`. -/
private def apart (a b : List ℕ) : Bool := a.all fun x => !b.any fun y => decide (x = y)

private theorem incl_eq_true {a b : List ℕ} : incl a b = true ↔ ∀ x ∈ a, x ∈ b := by
  simp [incl]

private theorem apart_eq_true {a b : List ℕ} : apart a b = true ↔ ∀ x ∈ a, x ∉ b := by
  simp only [apart, List.all_eq_true, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
  exact ⟨fun h x hx hb => h x hx x hb rfl, fun h x hx y hy hxy => h x hx (hxy ▸ hy)⟩

/-- The metric conditions on the species `X`. -/
private def wfOk (i : MinimumUltrametricTreeInstance) (X : List ℕ) : Bool :=
  X.all fun a => X.all fun b =>
    decide (a = b ↔ entry i a b = 0) && decide (entry i a b = entry i b a) &&
      X.all fun c => decide (entry i a c ≤ entry i a b + entry i b c)

/-- A record lists a nonempty set of species below `N`, at a date at least each of their
distances. -/
private def recOk (N : ℕ) (i : MinimumUltrametricTreeInstance) (ρ : Rec) : Bool :=
  ρ.1.any (fun _ => true) && ρ.1.all (fun a => decide (a < N)) &&
    ρ.1.all fun a => ρ.1.all fun b => decide (entry i a b ≤ ρ.2)

/-- The clusters of the records `ρ` and `σ` are nested or disjoint, and if the cluster of `ρ` is
contained in that of `σ`, then the date of `ρ` is at most that of `σ`, strictly so when the
containment is proper. The date test is thus for one direction only; `check` applies `pairOk`
to each pair of records in both orders. -/
private def pairOk (ρ σ : Rec) : Bool :=
  (incl ρ.1 σ.1 || incl σ.1 ρ.1 || apart ρ.1 σ.1) &&
    (!incl ρ.1 σ.1 || decide (ρ.2 ≤ σ.2) && (incl σ.1 ρ.1 || decide (ρ.2 < σ.2)))

/-- The record of the leaf `x`. -/
private def single (x : ℕ) (ρ : Rec) : Bool :=
  ρ.1.any (fun a => decide (x = a)) && ρ.1.all (fun a => decide (x = a)) && decide (ρ.2 = 0)

/-- The record `ρ` is the root, or the date `ρ.2 + e` is that of a strictly larger record and
at most that of every strictly larger record. -/
private def parentOk (X : List ℕ) (R : List Rec) (ρ : Rec) (e : ℕ) : Bool :=
  (incl X ρ.1 || R.any fun σ => incl ρ.1 σ.1 && !incl σ.1 ρ.1 && decide (σ.2 = ρ.2 + e)) &&
    R.all fun σ => !incl ρ.1 σ.1 || incl σ.1 ρ.1 || decide (ρ.2 + e ≤ σ.2)

/-- The check of a certificate on a decoded instance. -/
private def check (i : MinimumUltrametricTreeInstance) (c : Certificate) : Bool :=
  MaximumLeafSpanningTree.ascending id c.2.1 c.1 && decide (c.2.1.length = c.1) &&
    decide (i.1.length = c.1) && i.1.all (fun row => decide (row.length = c.1)) &&
    wfOk i c.2.1 && c.2.2.1.all (recOk c.1 i) &&
    c.2.2.1.all (fun ρ => c.2.2.1.all (pairOk ρ)) &&
    c.2.1.all (fun x => c.2.2.1.any (single x)) && c.2.2.1.any (fun ρ => incl c.2.1 ρ.1) &&
    decide (c.2.2.1.length = c.2.2.2.length) &&
    (c.2.2.1.zip c.2.2.2).all (fun p => parentOk c.2.1 c.2.2.1 p.1 p.2) &&
    decide (c.2.2.2.sum ≤ i.2 + i.2)

private theorem recOk_eq_true {N : ℕ} {i : MinimumUltrametricTreeInstance} {ρ : Rec} :
    recOk N i ρ = true ↔ (∃ a, a ∈ ρ.1) ∧ (∀ a ∈ ρ.1, a < N) ∧
      ∀ a ∈ ρ.1, ∀ b ∈ ρ.1, entry i a b ≤ ρ.2 := by
  simp [recOk, and_assoc]

private theorem pairOk_eq_true {ρ σ : Rec} : pairOk ρ σ = true ↔
    (incl ρ.1 σ.1 = true ∨ incl σ.1 ρ.1 = true ∨ apart ρ.1 σ.1 = true) ∧
      (incl ρ.1 σ.1 = true → ρ.2 ≤ σ.2 ∧ (incl σ.1 ρ.1 = true ∨ ρ.2 < σ.2)) := by
  unfold pairOk
  cases incl ρ.1 σ.1 <;> cases incl σ.1 ρ.1 <;> cases apart ρ.1 σ.1 <;> simp

private theorem single_eq_true {x : ℕ} {ρ : Rec} :
    single x ρ = true ↔ x ∈ ρ.1 ∧ (∀ a ∈ ρ.1, x = a) ∧ ρ.2 = 0 := by
  simp [single, and_assoc]

private theorem parentOk_eq_true {X : List ℕ} {R : List Rec} {ρ : Rec} {e : ℕ} :
    parentOk X R ρ e = true ↔
      (incl X ρ.1 = true ∨ ∃ σ ∈ R, incl ρ.1 σ.1 = true ∧ incl σ.1 ρ.1 = false ∧ σ.2 = ρ.2 + e) ∧
        ∀ σ ∈ R, incl ρ.1 σ.1 = true → incl σ.1 ρ.1 = false → ρ.2 + e ≤ σ.2 := by
  simp only [parentOk, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, and_assoc]
  apply and_congr Iff.rfl
  apply forall₂_congr
  intro σ _
  cases incl ρ.1 σ.1 <;> cases incl σ.1 ρ.1 <;> simp

/-! ### Soundness -/

/-- The leaves of `Fin n` listed in `l`. -/
private def toFin (n : ℕ) (l : List ℕ) : Finset (Fin n) := Finset.univ.filter fun x => x.val ∈ l

private theorem mem_toFin {n : ℕ} {l : List ℕ} {x : Fin n} : x ∈ toFin n l ↔ x.val ∈ l := by
  simp [toFin]

private theorem incl_iff {n : ℕ} {a b : List ℕ} (ha : ∀ x ∈ a, x < n) :
    incl a b = true ↔ toFin n a ⊆ toFin n b := by
  rw [incl_eq_true]
  constructor
  · intro h x hx
    exact mem_toFin.2 (h _ (mem_toFin.1 hx))
  · intro h x hx
    exact mem_toFin.1 (@h ⟨x, ha x hx⟩ (mem_toFin.2 hx))

private theorem apart_iff {n : ℕ} {a b : List ℕ} (ha : ∀ x ∈ a, x < n) :
    apart a b = true ↔ Disjoint (toFin n a) (toFin n b) := by
  rw [apart_eq_true, Finset.disjoint_left]
  constructor
  · intro h x hx hy
    exact h _ (mem_toFin.1 hx) (mem_toFin.1 hy)
  · intro h x hx hy
    exact @h ⟨x, ha x hx⟩ (mem_toFin.2 hx) (mem_toFin.2 hy)

/-- A sum over the distinct entries of a list of pairs is at most the sum of all its second
components. -/
private theorem sum_toFinset_le {β : Type} [DecidableEq β] (l : List (β × ℕ)) :
    ∑ p ∈ l.toFinset, p.2 ≤ (l.map Prod.snd).sum := by
  rw [Finset.sum_list_map_count]
  refine Finset.sum_le_sum fun p hp => ?_
  have : 1 ≤ l.count p := List.count_pos_iff.2 (List.mem_toFinset.1 hp)
  rw [smul_eq_mul]
  nlinarith

/-- **Soundness.** A passing certificate gives a well-formed instance and a dated hierarchy
meeting the bound. -/
private theorem check_sound {i : MinimumUltrametricTreeInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ MinimumUltrametricTreeFeasible i := by
  obtain ⟨N, X, R, E⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hasc, hXN⟩, hMN⟩, hrows⟩, hwf⟩, hrec⟩, hpair⟩, hsing⟩, hroot⟩, hRE⟩, hpar⟩,
    hsum⟩ := h
  subst hMN
  rw [MaximumLeafSpanningTree.ascending_iff] at hasc
  obtain ⟨hXne, hXpw, hXlt⟩ := hasc
  rw [List.map_id] at hXpw
  have hX : ∀ v < i.1.length, v ∈ X := fun v hv =>
    MaximumLeafSpanningTree.mem_of_pairwise hXpw hXlt hXN hv
  simp only [List.all_eq_true, decide_eq_true_eq] at hrows hrec hpair
  simp only [List.all_eq_true, List.any_eq_true] at hsing hroot hpar
  simp only [wfOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
  have hpos : 0 < i.1.length := by
    rw [← hXN]
    exact List.length_pos_iff.2 hXne
  refine ⟨⟨hpos, hrows, fun a ha b hb => ?_⟩, ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hwf a (hX a ha) b (hX b hb)
    exact ⟨h1, h2, fun c hc => h3 c (hX c hc)⟩
  have hlt : ∀ ρ ∈ R, ∀ a ∈ ρ.1, a < i.1.length := fun ρ hρ =>
    (recOk_eq_true.1 (hrec ρ hρ)).2.1
  let H : Finset (Finset (Fin i.1.length)) := (R.map fun ρ => toFin i.1.length ρ.1).toFinset
  have memH : ∀ {C}, C ∈ H ↔ ∃ ρ ∈ R, toFin i.1.length ρ.1 = C := by
    intro C
    simp [H]
  have hmono : ∀ ρ ∈ R, ∀ σ ∈ R, toFin i.1.length ρ.1 ⊆ toFin i.1.length σ.1 →
      ρ.2 ≤ σ.2 ∧ (toFin i.1.length ρ.1 ⊂ toFin i.1.length σ.1 → ρ.2 < σ.2) := by
    intro ρ hρ σ hσ hsub
    obtain ⟨-, h2⟩ := pairOk_eq_true.1 (hpair ρ hρ σ hσ)
    obtain ⟨hle, hor⟩ := h2 ((incl_iff (hlt ρ hρ)).2 hsub)
    refine ⟨hle, fun hss => ?_⟩
    rcases hor with h' | h'
    · exact absurd ((incl_iff (hlt σ hσ)).1 h') hss.2
    · exact h'
  let hd : Finset (Fin i.1.length) → ℝ := fun C =>
    ((R.find? fun ρ => decide (toFin i.1.length ρ.1 = C)).map fun ρ => (ρ.2 : ℝ)).getD 0
  have hdate : ∀ ρ ∈ R, hd (toFin i.1.length ρ.1) = ρ.2 := by
    intro ρ hρ
    simp only [hd]
    cases hf : R.find? (fun σ => decide (toFin i.1.length σ.1 = toFin i.1.length ρ.1)) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (decide_eq_true rfl) (hf ρ hρ)
    | some σ =>
      have hσ := List.mem_of_find?_eq_some hf
      have he : toFin i.1.length σ.1 = toFin i.1.length ρ.1 := by
        simpa using List.find?_some hf
      change (σ.2 : ℝ) = ρ.2
      exact_mod_cast le_antisymm (hmono σ hσ ρ hρ (le_of_eq he)).1
        (hmono ρ hρ σ hσ (le_of_eq he.symm)).1
  have hlam : ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
    intro A hA B hB
    obtain ⟨ρ, hρ, rfl⟩ := memH.1 hA
    obtain ⟨σ, hσ, rfl⟩ := memH.1 hB
    rcases (pairOk_eq_true.1 (hpair ρ hρ σ hσ)).1 with h' | h' | h'
    · exact Or.inl ((incl_iff (hlt ρ hρ)).1 h')
    · exact Or.inr (Or.inl ((incl_iff (hlt σ hσ)).1 h'))
    · exact Or.inr (Or.inr ((apart_iff (hlt ρ hρ)).1 h'))
  have hne : ∀ C ∈ H, C.Nonempty := by
    intro C hC
    obtain ⟨ρ, hρ, rfl⟩ := memH.1 hC
    obtain ⟨a, ha⟩ := (recOk_eq_true.1 (hrec ρ hρ)).1
    exact ⟨⟨a, hlt ρ hρ a ha⟩, mem_toFin.2 ha⟩
  have hsingH : ∀ x : Fin i.1.length, ∃ σ ∈ R, toFin i.1.length σ.1 = {x} ∧ σ.2 = 0 := by
    intro x
    obtain ⟨σ, hσ, hs⟩ := hsing x.val (hX x x.isLt)
    obtain ⟨hx, hall, h0⟩ := single_eq_true.1 hs
    refine ⟨σ, hσ, Finset.ext fun y => ?_, h0⟩
    rw [mem_toFin, Finset.mem_singleton]
    exact ⟨fun hy => (Fin.ext (hall _ hy)).symm, fun hy => hy ▸ hx⟩
  have hunivH : ∃ ρ ∈ R, toFin i.1.length ρ.1 = Finset.univ := by
    obtain ⟨ρ, hρ, hs⟩ := hroot
    exact ⟨ρ, hρ, Finset.eq_univ_iff_forall.2 fun x =>
      mem_toFin.2 (incl_eq_true.1 hs x.val (hX x x.isLt))⟩
  have hHier : IsHierarchy Finset.univ H := by
    refine ⟨?_, fun C hC => ⟨hne C hC, Finset.subset_univ C⟩, fun x _ => ?_, hlam⟩
    · obtain ⟨ρ, hρ, he⟩ := hunivH
      exact memH.2 ⟨ρ, hρ, he⟩
    · obtain ⟨σ, hσ, he, -⟩ := hsingH x
      exact memH.2 ⟨σ, hσ, he⟩
  have hdmono : ∀ C ∈ H, ∀ D ∈ H, C ⊆ D → hd C ≤ hd D ∧ (C ⊂ D → hd C < hd D) := by
    intro C hC D hD hCD
    obtain ⟨ρ, hρ, rfl⟩ := memH.1 hC
    obtain ⟨σ, hσ, rfl⟩ := memH.1 hD
    rw [hdate ρ hρ, hdate σ hσ]
    obtain ⟨h1, h2⟩ := hmono ρ hρ σ hσ hCD
    exact ⟨by exact_mod_cast h1, fun hss => by exact_mod_cast h2 hss⟩
  have hssu : ∀ {C : Finset (Fin i.1.length)}, C ≠ Finset.univ → C ⊂ Finset.univ := fun hCu =>
    Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, hCu⟩
  refine ⟨H, hd, above H, hHier, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨σ, hσ, he, h0⟩ := hsingH x
    rw [← he, hdate σ hσ, h0, Nat.cast_zero]
  · intro C hC D hD hCD
    exact (hdmono C hC D hD hCD.subset).2 hCD
  · intro C hC hCu
    exact above_spec hlam (hne C hC) hHier.1 (hssu hCu)
  · intro x y _ C hC hx hy _
    obtain ⟨ρ, hρ, rfl⟩ := memH.1 hC
    rw [hdate ρ hρ]
    exact_mod_cast (recOk_eq_true.1 (hrec ρ hρ)).2.2 _ (mem_toFin.1 hx) _ (mem_toFin.1 hy)
  -- the weight: each non-root cluster has a record whose edge weight is its edge length
  have hparE : ∀ C ∈ H.erase Finset.univ, ∃ p ∈ R.zip E, toFin i.1.length p.1.1 = C ∧
      hd (above H C) - hd C = p.2 := by
    intro C hC
    obtain ⟨hCu, hCH⟩ := Finset.mem_erase.1 hC
    obtain ⟨ρ, hρ, rfl⟩ := memH.1 hCH
    obtain ⟨k, hk, hkρ⟩ := List.getElem_of_mem hρ
    have hkE : k < E.length := hRE ▸ hk
    have hkz : k < (R.zip E).length := by simp [List.length_zip, hk, hkE]
    have hmem : (ρ, E[k]) ∈ R.zip E := by
      have := List.getElem_mem hkz
      rwa [List.getElem_zip, hkρ] at this
    refine ⟨(ρ, E[k]), hmem, rfl, ?_⟩
    obtain ⟨hleft, hall⟩ := parentOk_eq_true.1 (hpar _ hmem)
    have hnotroot : ¬ incl X ρ.1 = true := fun hs => hCu (Finset.eq_univ_iff_forall.2 fun x =>
      mem_toFin.2 (incl_eq_true.1 hs x.val (hX x x.isLt)))
    obtain ⟨σ, hσ, hs1, hs2, hσe⟩ := hleft.resolve_left hnotroot
    obtain ⟨hA, hCA, hAmin⟩ := above_spec hlam (hne _ hCH) hHier.1 (hssu hCu)
    obtain ⟨τ, hτ, hτA⟩ := memH.1 hA
    have hCσ : toFin i.1.length ρ.1 ⊂ toFin i.1.length σ.1 := by
      refine ⟨(incl_iff (hlt ρ hρ)).1 hs1, fun h' => ?_⟩
      rw [(incl_iff (hlt σ hσ)).2 h'] at hs2
      exact Bool.noConfusion hs2
    have hσH : toFin i.1.length σ.1 ∈ H := memH.2 ⟨σ, hσ, rfl⟩
    have h1 : hd (above H (toFin i.1.length ρ.1)) ≤ σ.2 := by
      rw [← hdate σ hσ]
      exact (hdmono _ hA _ hσH (hAmin _ hσH hCσ)).1
    have hsub1 : incl ρ.1 τ.1 = true := by
      rw [incl_iff (hlt ρ hρ), hτA]
      exact hCA.subset
    have hsub2 : incl τ.1 ρ.1 = false := by
      cases hb : incl τ.1 ρ.1
      · rfl
      · rw [incl_iff (hlt τ hτ), hτA] at hb
        exact absurd hb hCA.2
    have h2 : ((ρ.2 + E[k] : ℕ) : ℝ) ≤ hd (above H (toFin i.1.length ρ.1)) := by
      rw [← hτA, hdate τ hτ]
      exact_mod_cast hall τ hτ hsub1 hsub2
    rw [hdate ρ hρ]
    have h3 : (σ.2 : ℝ) = ρ.2 + E[k] := by exact_mod_cast hσe
    push_cast at h2 ⊢
    linarith
  choose! pick hpickmem hpickC hpickw using hparE
  have hinj : Set.InjOn pick ↑(H.erase Finset.univ) := by
    intro C hC D hD he
    rw [← hpickC C hC, ← hpickC D hD, he]
  have hle : ∑ C ∈ H.erase Finset.univ, (pick C).2 ≤ E.sum := by
    rw [← Finset.sum_image (g := pick) (f := fun p => p.2) hinj]
    calc ∑ p ∈ (H.erase Finset.univ).image pick, p.2 ≤ ∑ p ∈ (R.zip E).toFinset, p.2 :=
          Finset.sum_le_sum_of_subset fun p hp => by
            obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hp
            exact List.mem_toFinset.2 (hpickmem C hC)
      _ ≤ ((R.zip E).map Prod.snd).sum := sum_toFinset_le _
      _ = E.sum := by rw [List.map_snd_zip (le_of_eq hRE.symm)]
  have he : ∑ C ∈ H.erase Finset.univ, (hd (above H C) - hd C) =
      ∑ C ∈ H.erase Finset.univ, ((pick C).2 : ℝ) :=
    Finset.sum_congr rfl fun C hC => by rw [hpickw C hC]
  have hle' : (∑ C ∈ H.erase Finset.univ, ((pick C).2 : ℝ)) ≤ i.2 + i.2 := by
    exact_mod_cast hle.trans hsum
  simp only [div_eq_mul_inv, ← Finset.sum_mul, he]
  linarith

/-! ### Completeness -/

private theorem toFin_toList {n : ℕ} (C : Finset (Fin n)) :
    toFin n (C.toList.map Fin.val) = C := by
  ext x
  simp [mem_toFin, Fin.val_inj]

private theorem lt_of_mem_toList {n : ℕ} {C : Finset (Fin n)} :
    ∀ a ∈ C.toList.map Fin.val, a < n := by
  intro a ha
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
  exact x.isLt

/-- **Completeness.** A well-formed feasible instance whose entries are below `T` has a passing
certificate listing at most `n (n + 1)` clusters of at most `n` species below `n`, with dates
and weights below `T`. -/
-- Lowering the date of each cluster to the largest distance within it keeps every condition and
-- does not increase the total weight, since each cluster that is not a leaf is the parent of
-- some cluster. Merging each cluster dated like its parent into the parent then restores
-- strictly increasing dates without increasing the total weight.
private theorem check_complete {i : MinimumUltrametricTreeInstance} (hw : WellFormed i)
    (hf : MinimumUltrametricTreeFeasible i) {T : ℕ}
    (hT : ∀ a < i.1.length, ∀ b < i.1.length, entry i a b < T) :
    ∃ c : Certificate, check i c = true ∧ c.1 = i.1.length ∧
      c.2.1 = List.range i.1.length ∧ c.2.2.1.length ≤ i.1.length * (i.1.length + 1) ∧
      c.2.2.2.length = c.2.2.1.length ∧
      (∀ ρ ∈ c.2.2.1, ρ.1.length ≤ i.1.length ∧ (∀ a ∈ ρ.1, a < i.1.length) ∧ ρ.2 < T) ∧
      ∀ e ∈ c.2.2.2, e < T := by
  obtain ⟨H, h, par, hH, h0, hlt, hpar, hleaf, hsum⟩ := hf
  obtain ⟨hpos, hrows, hmet⟩ := hw
  obtain ⟨hHuniv, hHne, hHsing, hHlam⟩ := hH
  let g : Finset (Fin i.1.length) → ℕ := fun C => (C ×ˢ C).sup fun p => entry i p.1 p.2
  have g_mono : ∀ {C D : Finset (Fin i.1.length)}, C ⊆ D → g C ≤ g D := fun hCD =>
    Finset.sup_mono (Finset.product_subset_product hCD hCD)
  have le_g : ∀ {C : Finset (Fin i.1.length)} {x y : Fin i.1.length}, x ∈ C → y ∈ C →
      entry i x y ≤ g C := fun {C x y} hx hy => by
    exact Finset.le_sup (f := fun p : Fin i.1.length × Fin i.1.length => entry i p.1 p.2)
      (b := (x, y)) (Finset.mem_product.2 ⟨hx, hy⟩)
  have hT0 : 0 < T := lt_of_le_of_lt (Nat.zero_le _) (hT 0 hpos 0 hpos)
  have g_lt : ∀ C, g C < T := fun C =>
    (Finset.sup_lt_iff hT0).2 fun p _ => hT _ p.1.isLt _ p.2.isLt
  have g_single : ∀ x, g {x} = 0 := fun x => by
    simp only [g, Finset.singleton_product_singleton, Finset.sup_singleton]
    exact (hmet x x.isLt x x.isLt).1.1 rfl
  have h_mono : ∀ C ∈ H, ∀ D ∈ H, C ⊆ D → h C ≤ h D := fun C hC D hD hCD => by
    rcases eq_or_ne C D with rfl | hne
    · exact le_rfl
    · exact (hlt C hC D hD (Finset.ssubset_iff_subset_ne.2 ⟨hCD, hne⟩)).le
  have h_nonneg : ∀ C ∈ H, ∀ x ∈ C, 0 ≤ h C := fun C hC x hx => by
    have := h_mono {x} (hHsing x (Finset.mem_univ x)) C hC (Finset.singleton_subset_iff.2 hx)
    rwa [h0] at this
  have g_le_h : ∀ C ∈ H, (g C : ℝ) ≤ h C := fun C hC => by
    have hentry : ∀ p ∈ C ×ˢ C, (entry i p.1 p.2 : ℝ) ≤ h C := by
      rintro ⟨x, y⟩ hp
      obtain ⟨hx, hy⟩ := Finset.mem_product.1 hp
      by_cases hxy : x = y
      · subst hxy
        rw [(hmet x x.isLt x x.isLt).1.1 rfl, Nat.cast_zero]
        exact h_nonneg C hC x hx
      · obtain ⟨m, hm, hmin⟩ := exists_least (F := H.filter fun D => x ∈ D ∧ y ∈ D)
          ⟨C, Finset.mem_filter.2 ⟨hC, hx, hy⟩⟩ fun A hA B hB => by
            rw [Finset.mem_filter] at hA hB
            exact chain_of_mem hHlam hA.1 hB.1 hA.2.1 hB.2.1
        rw [Finset.mem_filter] at hm
        calc (entry i x y : ℝ) ≤ h m := hleaf x y hxy m hm.1 hm.2.1 hm.2.2
              fun D hD hxD hyD => hmin D (Finset.mem_filter.2 ⟨hD, hxD, hyD⟩)
          _ ≤ h C := h_mono m hm.1 C hC (hmin C (Finset.mem_filter.2 ⟨hC, hx, hy⟩))
    obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_sup (C ×ˢ C)
      ((hHne C hC).1.product (hHne C hC).1) fun p => entry i p.1 p.2
    change ((C ×ˢ C).sup fun p => entry i p.1 p.2 : ℕ) ≤ h C at *
    rw [hpe]
    exact hentry p hp
  have hssu : ∀ {C : Finset (Fin i.1.length)}, C ≠ Finset.univ → C ⊂ Finset.univ := fun hCu =>
    Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, hCu⟩
  -- merge each cluster dated like its parent into the parent
  let H₂ := H.filter fun C => C = Finset.univ ∨ g C < g (par C)
  have hH₂H : H₂ ⊆ H := Finset.filter_subset _ _
  have hlam₂ : ∀ A ∈ H₂, ∀ B ∈ H₂, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := fun A hA B hB =>
    hHlam A (hH₂H hA) B (hH₂H hB)
  have huniv₂ : Finset.univ ∈ H₂ := Finset.mem_filter.2 ⟨hHuniv, Or.inl rfl⟩
  have hsing₂ : ∀ x, {x} ∈ H₂ := fun x => by
    refine Finset.mem_filter.2 ⟨hHsing x (Finset.mem_univ x), ?_⟩
    by_cases hu : ({x} : Finset (Fin i.1.length)) = Finset.univ
    · exact Or.inl hu
    · right
      obtain ⟨-, hss, -⟩ := hpar {x} (hHsing x (Finset.mem_univ x)) hu
      obtain ⟨y, hy, hyx⟩ := Finset.exists_of_ssubset hss
      rw [Finset.mem_singleton] at hyx
      rw [g_single]
      have hxy : (x : ℕ) ≠ y := fun he => hyx (Fin.ext he).symm
      have hp : 0 < entry i x y := Nat.pos_of_ne_zero fun he =>
        hxy ((hmet x x.isLt y y.isLt).1.2 he)
      exact lt_of_lt_of_le hp (le_g (hss.subset (Finset.mem_singleton_self x)) hy)
  have hstrict₂ : ∀ C ∈ H₂, ∀ D ∈ H₂, C ⊂ D → g C < g D := fun C hC D hD hCD => by
    have hC' := Finset.mem_filter.1 hC
    have hCu : C ≠ Finset.univ := fun hu => hCD.2 (hu ▸ Finset.subset_univ D)
    rcases hC'.2 with hu | hg
    · exact absurd hu hCu
    · obtain ⟨-, -, hmin⟩ := hpar C hC'.1 hCu
      exact lt_of_lt_of_le hg (g_mono (hmin D (hH₂H hD) hCD))
  have hspec₂ : ∀ C ∈ H₂, C ≠ Finset.univ → above H₂ C ∈ H₂ ∧ C ⊂ above H₂ C ∧
      ∀ D ∈ H₂, C ⊂ D → above H₂ C ⊆ D := fun C hC hCu =>
    above_spec hlam₂ (hHne C (hH₂H hC)).1 huniv₂ (hssu hCu)
  have hup : ∀ C ∈ H₂, C ≠ Finset.univ → g (above H₂ C) ≤ g (par C) := by
    intro C hC hCu
    have hs := hspec₂ C hC hCu
    have key : ∀ k, ∀ E ∈ H, Fintype.card (Fin i.1.length) - E.card = k → C ⊂ E →
        g (above H₂ C) ≤ g E := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro E hE hk hCE
        by_cases hE₂ : E ∈ H₂
        · exact g_mono (hs.2.2 E hE₂ hCE)
        · have hEu : E ≠ Finset.univ := fun hu => hE₂ (hu ▸ huniv₂)
          have hgE : g (par E) ≤ g E := not_lt.1 fun h' =>
            hE₂ (Finset.mem_filter.2 ⟨hE, Or.inr h'⟩)
          obtain ⟨hpE, hEp, -⟩ := hpar E hE hEu
          have hcard : (par E).card ≤ Fintype.card (Fin i.1.length) := Finset.card_le_univ _
          have hlt' := Finset.card_lt_card hEp
          exact (ih _ (by omega) (par E) hpE rfl (hCE.trans hEp)).trans hgE
    obtain ⟨hpC, hCp, -⟩ := hpar C (hH₂H hC) hCu
    exact key _ (par C) hpC rfl hCp
  -- lowering the dates to `g` and merging does not increase the total weight
  have hcoef : ∑ C ∈ H.erase Finset.univ, ((g (par C) : ℝ) - g C) ≤
      ∑ C ∈ H.erase Finset.univ, (h (par C) - h C) := by
    set S := H.erase Finset.univ
    let δ : Finset (Fin i.1.length) → ℝ := fun C => h C - g C
    have hδ : ∀ C ∈ H, 0 ≤ δ C := fun C hC => sub_nonneg.2 (g_le_h C hC)
    have himgH : ∀ D ∈ S.image par, D ∈ H := fun D hD => by
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hD
      exact (hpar C (Finset.mem_of_mem_erase hC) (Finset.ne_of_mem_erase hC)).1
    have hsurj : S.filter (fun D => 2 ≤ D.card) ⊆ S.image par := by
      intro D hD
      obtain ⟨hDS, hD2⟩ := Finset.mem_filter.1 hD
      have hDH := Finset.mem_of_mem_erase hDS
      obtain ⟨x, hx⟩ := (hHne D hDH).1
      have hne : (H.filter (· ⊂ D)).Nonempty := ⟨{x}, Finset.mem_filter.2
        ⟨hHsing x (Finset.mem_univ x), Finset.ssubset_iff_subset_ne.2
          ⟨Finset.singleton_subset_iff.2 hx, fun he => by
            rw [← he, Finset.card_singleton] at hD2
            omega⟩⟩⟩
      obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image _ Finset.card hne
      rw [Finset.mem_filter] at hC
      have hCu : C ≠ Finset.univ := fun hu => hC.2.2 (hu ▸ Finset.subset_univ D)
      obtain ⟨hpC, hCp, hmin⟩ := hpar C hC.1 hCu
      have hpD : par C ⊆ D := hmin D hDH hC.2
      have hpe : par C = D := by
        by_contra hne'
        have := hmax (par C) (Finset.mem_filter.2 ⟨hpC, Finset.ssubset_iff_subset_ne.2 ⟨hpD, hne'⟩⟩)
        exact absurd (Finset.card_lt_card hCp) (not_lt.2 this)
      exact Finset.mem_image.2 ⟨C, Finset.mem_erase.2 ⟨hCu, hC.1⟩, hpe⟩
    have h1 : ∑ C ∈ S.filter (fun D => 2 ≤ D.card), δ C = ∑ C ∈ S, δ C := by
      refine Finset.sum_filter_of_ne fun C hC hne => ?_
      by_contra h2
      obtain ⟨x, hx⟩ := (hHne C (Finset.mem_of_mem_erase hC)).1
      have hCx : C = {x} := Finset.eq_singleton_iff_unique_mem.2
        ⟨hx, fun y hy => Finset.card_le_one.1 (by omega) y hy x hx⟩
      apply hne
      simp only [δ, hCx, h0, g_single, Nat.cast_zero, sub_zero]
    have h2 : ∑ C ∈ S.filter (fun D => 2 ≤ D.card), δ C ≤ ∑ D ∈ S.image par, δ D :=
      Finset.sum_le_sum_of_subset_of_nonneg hsurj fun D hD _ => hδ D (himgH D hD)
    have h3 : ∑ D ∈ S.image par, δ D ≤ ∑ C ∈ S, δ (par C) :=
      Finset.sum_image_le_of_nonneg fun D hD => hδ D (himgH D hD)
    have h4 : ∑ C ∈ S, δ C ≤ ∑ C ∈ S, δ (par C) := h1 ▸ h2.trans h3
    simp only [δ, Finset.sum_sub_distrib] at h4 ⊢
    linarith
  have hsum2 : ∑ C ∈ H.erase Finset.univ, (h (par C) - h C) ≤ i.2 + i.2 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul] at hsum
    linarith
  -- the certificate
  let L : List (Finset (Fin i.1.length)) := H₂.toList
  let rc : Finset (Fin i.1.length) → Rec := fun C => (C.toList.map Fin.val, g C)
  let w : Finset (Fin i.1.length) → ℕ := fun C =>
    if C = Finset.univ then 0 else g (above H₂ C) - g C
  have hmemL : ∀ {C}, C ∈ L ↔ C ∈ H₂ := Finset.mem_toList
  have hrecL : ∀ {ρ}, ρ ∈ L.map rc ↔ ∃ C ∈ H₂, rc C = ρ := by
    intro ρ
    simp only [List.mem_map, hmemL]
  have hw_le : ∀ C ∈ H₂, C ≠ Finset.univ → g C ≤ g (above H₂ C) := fun C hC hCu =>
    g_mono (hspec₂ C hC hCu).2.1.subset
  refine ⟨(i.1.length, List.range i.1.length, L.map rc, L.map w), ?_, rfl, rfl, ?_, by simp,
    ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, by simp⟩, by simp⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, by simp⟩, ?_⟩, ?_⟩
    · rw [MaximumLeafSpanningTree.ascending_iff, List.map_id]
      refine ⟨?_, List.pairwise_lt_range, fun a ha => List.mem_range.1 ha⟩
      rw [ne_eq, List.range_eq_nil]
      omega
    · simpa using hrows
    · simp only [wfOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range]
      intro a ha b hb
      obtain ⟨h1, h2, h3⟩ := hmet a ha b hb
      exact ⟨⟨h1, h2⟩, h3⟩
    · simp only [List.all_eq_true]
      intro ρ hρ
      obtain ⟨C, hC, rfl⟩ := hrecL.1 hρ
      refine recOk_eq_true.2 ⟨?_, lt_of_mem_toList, ?_⟩
      · obtain ⟨x, hx⟩ := (hHne C (hH₂H hC)).1
        exact ⟨x.val, List.mem_map.2 ⟨x, Finset.mem_toList.2 hx, rfl⟩⟩
      · intro a ha b hb
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
        exact le_g (Finset.mem_toList.1 hx) (Finset.mem_toList.1 hy)
    · simp only [List.all_eq_true]
      intro ρ hρ σ hσ
      obtain ⟨C, hC, rfl⟩ := hrecL.1 hρ
      obtain ⟨D, hD, rfl⟩ := hrecL.1 hσ
      have hsC := incl_iff (n := i.1.length) (b := D.toList.map Fin.val) (lt_of_mem_toList (C := C))
      have hsD := incl_iff (n := i.1.length) (b := C.toList.map Fin.val) (lt_of_mem_toList (C := D))
      have haC := apart_iff (n := i.1.length) (b := D.toList.map Fin.val)
        (lt_of_mem_toList (C := C))
      rw [toFin_toList, toFin_toList] at hsC hsD haC
      refine pairOk_eq_true.2 ⟨?_, fun hs => ⟨g_mono (hsC.1 hs), ?_⟩⟩
      · rcases hlam₂ C hC D hD with h' | h' | h'
        · exact Or.inl (hsC.2 h')
        · exact Or.inr (Or.inl (hsD.2 h'))
        · exact Or.inr (Or.inr (haC.2 h'))
      · by_cases h' : D ⊆ C
        · exact Or.inl (hsD.2 h')
        · exact Or.inr (hstrict₂ C hC D hD ⟨hsC.1 hs, h'⟩)
    · simp only [List.all_eq_true, List.any_eq_true, List.mem_range]
      intro x hx
      refine ⟨rc {⟨x, hx⟩}, hrecL.2 ⟨_, hsing₂ _, rfl⟩, single_eq_true.2 ⟨?_, ?_, g_single _⟩⟩
      · simp [rc]
      · simp [rc]
    · simp only [List.any_eq_true]
      refine ⟨rc Finset.univ, hrecL.2 ⟨_, huniv₂, rfl⟩, incl_eq_true.2 fun a ha => ?_⟩
      exact List.mem_map.2 ⟨⟨a, List.mem_range.1 ha⟩, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩
    · rw [List.zip_map', List.all_eq_true]
      intro p hp
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hp
      have hC₂ := hmemL.1 hC
      have hsC := fun (D : Finset (Fin i.1.length)) =>
        incl_iff (n := i.1.length) (b := D.toList.map Fin.val) (lt_of_mem_toList (C := C))
      have hsD := fun (D : Finset (Fin i.1.length)) =>
        incl_iff (n := i.1.length) (b := C.toList.map Fin.val) (lt_of_mem_toList (C := D))
      simp only [toFin_toList] at hsC hsD
      refine parentOk_eq_true.2 ⟨?_, ?_⟩
      · by_cases hCu : C = Finset.univ
        · left
          rw [incl_eq_true]
          intro a ha
          exact List.mem_map.2 ⟨⟨a, List.mem_range.1 ha⟩,
            Finset.mem_toList.2 (hCu ▸ Finset.mem_univ _), rfl⟩
        · right
          obtain ⟨hA, hCA, -⟩ := hspec₂ C hC₂ hCu
          refine ⟨rc (above H₂ C), hrecL.2 ⟨_, hA, rfl⟩, (hsC _).2 hCA.subset, ?_, ?_⟩
          · cases hb : incl (rc (above H₂ C)).1 (rc C).1
            · rfl
            · exact absurd ((hsD _).1 hb) hCA.2
          · simp only [rc, w, hCu, ↓reduceIte]
            have := hw_le C hC₂ hCu
            omega
      · intro σ hσ hs1 hs2
        obtain ⟨D, hD, rfl⟩ := hrecL.1 hσ
        have hCD : C ⊆ D := (hsC D).1 hs1
        have hDC : ¬ D ⊆ C := fun h' => by rw [(hsD D).2 h'] at hs2; exact Bool.noConfusion hs2
        have hCu : C ≠ Finset.univ := fun hu => hDC (hu ▸ Finset.subset_univ D)
        obtain ⟨-, -, hmin⟩ := hspec₂ C hC₂ hCu
        simp only [rc, w, hCu, ↓reduceIte]
        have h1 := hw_le C hC₂ hCu
        have h2 := g_mono (hmin D hD ⟨hCD, hDC⟩)
        omega
    · -- the total weight
      rw [Finset.sum_map_toList]
      have hwu : w Finset.univ = 0 := by simp [w]
      rw [← Finset.sum_erase H₂ hwu]
      have hcast : ((∑ C ∈ H₂.erase Finset.univ, w C : ℕ) : ℝ) ≤ i.2 + i.2 := by
        push_cast
        calc ∑ C ∈ H₂.erase Finset.univ, (w C : ℝ)
            = ∑ C ∈ H₂.erase Finset.univ, ((g (above H₂ C) : ℝ) - g C) :=
              Finset.sum_congr rfl fun C hC => by
                obtain ⟨hCu, hC₂⟩ := Finset.mem_erase.1 hC
                simp only [w, hCu, ↓reduceIte]
                rw [Nat.cast_sub (hw_le C hC₂ hCu)]
          _ ≤ ∑ C ∈ H₂.erase Finset.univ, ((g (par C) : ℝ) - g C) :=
              Finset.sum_le_sum fun C hC => by
                obtain ⟨hCu, hC₂⟩ := Finset.mem_erase.1 hC
                have := hup C hC₂ hCu
                have : (g (above H₂ C) : ℝ) ≤ g (par C) := by exact_mod_cast this
                linarith
          _ ≤ ∑ C ∈ H.erase Finset.univ, ((g (par C) : ℝ) - g C) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase _ hH₂H)
                fun C hC _ => by
                  obtain ⟨hCu, hCH⟩ := Finset.mem_erase.1 hC
                  have := g_mono (hpar C hCH hCu).2.1.subset
                  have : (g C : ℝ) ≤ g (par C) := by exact_mod_cast this
                  linarith
          _ ≤ ∑ C ∈ H.erase Finset.univ, (h (par C) - h C) := hcoef
          _ ≤ i.2 + i.2 := hsum2
      exact_mod_cast hcast
  · simp only [List.length_map]
    exact (Finset.length_toList H₂ ▸ card_laminar_le (fun C hC => (hHne C (hH₂H hC)).1) hlam₂)
  · intro ρ hρ
    obtain ⟨C, -, rfl⟩ := hrecL.1 hρ
    refine ⟨?_, lt_of_mem_toList, g_lt C⟩
    simpa [rc] using C.card_le_univ
  · intro e he
    obtain ⟨C, -, rfl⟩ := List.mem_map.1 he
    simp only [w]
    split_ifs
    · exact hT0
    · exact lt_of_le_of_lt (Nat.sub_le _ _) (g_lt _)

/-! ### The check on raw bit strings -/

open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-- Equality of decoded numbers. -/
private def natEq (a b : Bits) : Bool := decide (decodeNat a = decodeNat b)

/-- Strict order of decoded numbers. -/
private def natLt (a b : Bits) : Bool := decide (decodeNat a < decodeNat b)

/-- Order of decoded numbers. -/
private def natLe (a b : Bits) : Bool := !decide (decodeNat b < decodeNat a)

/-- The sum of two decoded numbers, encoded. -/
private def plus (a b : Bits) : Bits := encodeNat (decodeNat a + decodeNat b)

/-- The raw entry in row `a`, column `b` of a raw matrix. -/
private def ent (M a b : Bits) : Bits := frameAt b (frameAt a M)

/-- The number `x` occurs in the list `l`. -/
private def memR (x l : Bits) : Bool := anyF natEq x l

/-- `incl` on raw lists. -/
private def subR (a b : Bits) : Bool := allF (fun b x => memR x b) b a

/-- `apart` on raw lists. -/
private def apartR (a b : Bits) : Bool := allF (fun b x => !memR x b) b a

/-- Triangle inequality at `c`, read on `delimit M ++ delimit a ++ b`. -/
private def wf3 (s c : Bits) : Bool :=
  natLe (ent (firstFrame s) (firstFrame (afterFrame s)) c)
    (plus (ent (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)))
      (ent (firstFrame s) (afterFrame (afterFrame s)) c))

/-- The metric conditions at `(a, b)`, read on `delimit M ++ delimit a ++ X`. -/
private def wf2 (s b : Bits) : Bool :=
  (natEq (firstFrame (afterFrame s)) b ==
      natEq (ent (firstFrame s) (firstFrame (afterFrame s)) b) []) &&
    natEq (ent (firstFrame s) (firstFrame (afterFrame s)) b)
      (ent (firstFrame s) b (firstFrame (afterFrame s))) &&
    allF wf3 (delimit (firstFrame s) ++ delimit (firstFrame (afterFrame s)) ++ b)
      (afterFrame (afterFrame s))

/-- The metric conditions at `a`, read on `delimit M ++ X`. -/
private def wf1 (s a : Bits) : Bool :=
  allF wf2 (delimit (firstFrame s) ++ delimit a ++ afterFrame s) (afterFrame s)

/-- The distance bound at `b`, read on `delimit M ++ delimit d ++ a`. -/
private def leaf2 (s b : Bits) : Bool :=
  natLe (ent (firstFrame s) (afterFrame (afterFrame s)) b) (firstFrame (afterFrame s))

/-- The distance bounds at `a`, read on `delimit M ++ delimit d ++ C`. -/
private def leaf1 (s a : Bits) : Bool :=
  allF leaf2 (delimit (firstFrame s) ++ delimit (firstFrame (afterFrame s)) ++ a)
    (afterFrame (afterFrame s))

/-- `recOk` on a raw record `ρ`, read on `delimit N ++ M`. -/
private def recR (s ρ : Bits) : Bool :=
  anyF (fun _ _ => natEq [] []) [] (firstFrame ρ) && allF (fun N a => natLt a N) (firstFrame s)
    (firstFrame ρ) &&
    allF leaf1 (delimit (afterFrame s) ++ delimit (afterFrame ρ) ++ firstFrame ρ) (firstFrame ρ)

/-- `pairOk` on raw records. -/
private def pairR (ρ σ : Bits) : Bool :=
  (subR (firstFrame ρ) (firstFrame σ) || subR (firstFrame σ) (firstFrame ρ) ||
      apartR (firstFrame ρ) (firstFrame σ)) &&
    (!subR (firstFrame ρ) (firstFrame σ) || natLe (afterFrame ρ) (afterFrame σ) &&
      (subR (firstFrame σ) (firstFrame ρ) || natLt (afterFrame ρ) (afterFrame σ)))

/-- `single` on a raw record. -/
private def singR (x ρ : Bits) : Bool :=
  anyF natEq x (firstFrame ρ) && allF natEq x (firstFrame ρ) && natEq (afterFrame ρ) []

/-- The test for a strictly larger record at the parent's date, read on
`delimit (delimit ρ ++ e) ++ σ`. -/
private def par1 (s σ : Bits) : Bool :=
  subR (firstFrame (firstFrame s)) (firstFrame σ) &&
    !subR (firstFrame σ) (firstFrame (firstFrame s)) &&
    natEq (afterFrame σ) (plus (afterFrame (firstFrame s)) (afterFrame s))

/-- The test that the parent's date is at most that of a strictly larger record. -/
private def par2 (s σ : Bits) : Bool :=
  !subR (firstFrame (firstFrame s)) (firstFrame σ) ||
    subR (firstFrame σ) (firstFrame (firstFrame s)) ||
    natLe (plus (afterFrame (firstFrame s)) (afterFrame s)) (afterFrame σ)

/-- `parentOk` on a raw record and weight, read on `delimit X ++ R`. -/
private def parR (s ρ e : Bits) : Bool :=
  (subR (firstFrame s) (firstFrame ρ) || anyF par1 (delimit ρ ++ e) (afterFrame s)) &&
    allF par2 (delimit ρ ++ e) (afterFrame s)

/-- The check on the raw fields of an instance and a certificate. -/
private def checkFields (M K N X R E : Bits) : Bool :=
  all2 MaximumLeafSpanningTree.natLtRaw [] X (afterFrame X ++ delimit N) &&
    frameCountEq N X && frameCountEq N M && allF frameCountEq N M &&
    allF wf1 (delimit M ++ X) X && allF recR (delimit N ++ M) R &&
    allF (fun R ρ => allF pairR ρ R) R R &&
    allF (fun R x => anyF singR x R) R X && anyF (fun X ρ => subR X (firstFrame ρ)) X R &&
    all2 parR (delimit X ++ R) R E &&
    natLe (firstFrame (Partition.reduceToSubsetSum E)) (plus K K)

/-- The check on a raw instance and a raw certificate. -/
private def checkRaw (x w : Bits) : Bool :=
  checkFields (firstFrame x) (afterFrame x) (firstFrame w) (firstFrame (afterFrame w))
    (firstFrame (afterFrame (afterFrame w))) (afterFrame (afterFrame (afterFrame w)))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := MinimumUltrametricTreeInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded data -/

private theorem decode_nat {p : Bits} {a : ℕ} (h : bitDecode (α := ℕ) p = some a) :
    decodeNat p = a := Option.some.inj h

private theorem decode_nil_nat : bitDecode (α := ℕ) [] = some 0 :=
  congrArg some ((decodeNat_eq_zero_iff []).2 rfl)

private theorem frameAt_getD {α : Type} [BitstringEncoding α] {xs : Bits} {as : List α} {d : α}
    (h : bitDecode (α := List α) xs = some as) (hd : bitDecode (α := α) [] = some d) (j : Bits) :
    bitDecode (α := α) (frameAt j xs) = some (as.getD (decodeNat j) d) := by
  by_cases hj : decodeNat j < as.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact frameAt_decode h hj
  · rw [List.getD_eq_default _ _ (not_lt.1 hj)]
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
    have hl := length_eq_of_mapM_eq_some _ hm
    have he : frameAt j xs = [] := by
      simp only [frameAt, hb]
      exact List.getD_eq_default _ _ (by omega)
    rw [he, hd]

private theorem ent_eq {Mw : Bits} {i : MinimumUltrametricTreeInstance}
    (hM : bitDecode Mw = some i.1) (a b : Bits) :
    decodeNat (ent Mw a b) = entry i (decodeNat a) (decodeNat b) :=
  decode_nat (frameAt_getD (frameAt_getD hM rfl a) decode_nil_nat b)

private theorem decodeNat_nil : decodeNat [] = 0 := (decodeNat_eq_zero_iff []).2 rfl

private theorem natLe_eq (a b : Bits) : natLe a b = decide (decodeNat a ≤ decodeNat b) := by
  unfold natLe
  by_cases h : decodeNat b < decodeNat a
  · simp [h, not_le.2 h]
  · simp [h, not_lt.1 h]

private theorem plus_eq (a b : Bits) : decodeNat (plus a b) = decodeNat a + decodeNat b :=
  decode_encodeNat _

private theorem memR_eq {x l : Bits} {a : ℕ} {as : List ℕ} (hx : bitDecode (α := ℕ) x = some a)
    (hl : bitDecode l = some as) : memR x l = as.any fun y => decide (a = y) :=
  anyF_decode hl fun b y hb => by simp only [natEq, decode_nat hx, decode_nat hb]

private theorem subR_eq {a b : Bits} {as bs : List ℕ} (ha : bitDecode a = some as)
    (hb : bitDecode b = some bs) : subR a b = incl as bs :=
  allF_decode ha fun _ _ hx => memR_eq hx hb

private theorem apartR_eq {a b : Bits} {as bs : List ℕ} (ha : bitDecode a = some as)
    (hb : bitDecode b = some bs) : apartR a b = apart as bs :=
  allF_decode ha fun _ _ hx => by rw [memR_eq hx hb]

private theorem decide_iff_eq (p q : Prop) [Decidable p] [Decidable q] :
    (decide p == decide q) = decide (p ↔ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private theorem wf_eq {Mw Xw : Bits} {i : MinimumUltrametricTreeInstance} {X : List ℕ}
    (hM : bitDecode Mw = some i.1) (hX : bitDecode Xw = some X) :
    allF wf1 (delimit Mw ++ Xw) Xw = wfOk i X := by
  unfold wfOk
  refine allF_decode hX fun pa a hpa => ?_
  simp only [wf1, firstFrame_delimit, afterFrame_delimit]
  refine allF_decode hX fun pb b hpb => ?_
  simp only [wf2, List.append_assoc, firstFrame_delimit, afterFrame_delimit]
  rw [allF_decode hX (Q := fun c => decide (entry i a c ≤ entry i a b + entry i b c))
    fun pc c hpc => by
      simp only [wf3, firstFrame_delimit, afterFrame_delimit, natLe_eq,
        plus_eq, ent_eq hM, decode_nat hpa, decode_nat hpb, decode_nat hpc]]
  simp only [natEq, ent_eq hM, decode_nat hpa, decode_nat hpb, decide_iff_eq, decodeNat_nil]

private theorem recR_eq {Nw Mw ρw : Bits} {i : MinimumUltrametricTreeInstance} {N : ℕ} {ρ : Rec}
    (hN : bitDecode (α := ℕ) Nw = some N) (hM : bitDecode Mw = some i.1)
    (hρ : bitDecode ρw = some ρ) : recR (delimit Nw ++ Mw) ρw = recOk N i ρ := by
  obtain ⟨hC, hd⟩ := decode_pair_fields hρ
  simp only [recR, recOk, List.append_assoc, firstFrame_delimit, afterFrame_delimit]
  rw [anyF_decode hC (Q := fun _ => true) fun _ _ _ => by simp [natEq],
    allF_decode hC (Q := fun a => decide (a < N)) fun p a hp => by
      simp only [natLt, decode_nat hp, decode_nat hN],
    allF_decode hC (Q := fun a => ρ.1.all fun b => decide (entry i a b ≤ ρ.2)) fun pa a hpa => by
      simp only [leaf1, List.append_assoc, firstFrame_delimit, afterFrame_delimit]
      exact allF_decode hC fun pb b hpb => by
        simp only [leaf2, firstFrame_delimit, afterFrame_delimit, natLe_eq,
          ent_eq hM, decode_nat hpa, decode_nat hpb, decode_nat hd]]

private theorem pairR_eq {ρw σw : Bits} {ρ σ : Rec} (hρ : bitDecode ρw = some ρ)
    (hσ : bitDecode σw = some σ) : pairR ρw σw = pairOk ρ σ := by
  obtain ⟨hρ₁, hρ₂⟩ := decode_pair_fields hρ
  obtain ⟨hσ₁, hσ₂⟩ := decode_pair_fields hσ
  simp only [pairR, pairOk, subR_eq hρ₁ hσ₁, subR_eq hσ₁ hρ₁, apartR_eq hρ₁ hσ₁, natLe_eq, natLt,
    decode_nat hρ₂, decode_nat hσ₂]

private theorem singR_eq {xw ρw : Bits} {x : ℕ} {ρ : Rec} (hx : bitDecode (α := ℕ) xw = some x)
    (hρ : bitDecode ρw = some ρ) : singR xw ρw = single x ρ := by
  obtain ⟨hρ₁, hρ₂⟩ := decode_pair_fields hρ
  have h3 : natEq (afterFrame ρw) [] = decide (ρ.2 = 0) := by
    simp only [natEq, decode_nat hρ₂, decodeNat_nil]
  simp only [singR, single, h3]
  rw [anyF_decode hρ₁ (Q := fun a => decide (x = a)) fun p a hp => by
      simp only [natEq, decode_nat hx, decode_nat hp],
    allF_decode hρ₁ (Q := fun a => decide (x = a)) fun p a hp => by
      simp only [natEq, decode_nat hx, decode_nat hp]]

private theorem parR_eq {Xw Rw ρw ew : Bits} {X : List ℕ} {R : List Rec} {ρ : Rec} {e : ℕ}
    (hX : bitDecode Xw = some X) (hR : bitDecode Rw = some R) (hρ : bitDecode ρw = some ρ)
    (he : bitDecode (α := ℕ) ew = some e) : parR (delimit Xw ++ Rw) ρw ew = parentOk X R ρ e := by
  obtain ⟨hρ₁, hρ₂⟩ := decode_pair_fields hρ
  simp only [parR, parentOk, firstFrame_delimit, afterFrame_delimit, subR_eq hX hρ₁]
  rw [anyF_decode hR (Q := fun σ => incl ρ.1 σ.1 && !incl σ.1 ρ.1 && decide (σ.2 = ρ.2 + e))
      fun σw σ hσ => by
        obtain ⟨hσ₁, hσ₂⟩ := decode_pair_fields hσ
        simp only [par1, firstFrame_delimit, afterFrame_delimit, subR_eq hρ₁ hσ₁,
          subR_eq hσ₁ hρ₁, natEq, plus_eq, decode_nat hρ₂, decode_nat hσ₂, decode_nat he],
    allF_decode hR (Q := fun σ => !incl ρ.1 σ.1 || incl σ.1 ρ.1 || decide (ρ.2 + e ≤ σ.2))
      fun σw σ hσ => by
        obtain ⟨hσ₁, hσ₂⟩ := decode_pair_fields hσ
        simp only [par2, firstFrame_delimit, afterFrame_delimit, subR_eq hρ₁ hσ₁,
          subR_eq hσ₁ hρ₁, natLe_eq, plus_eq, decode_nat hρ₂, decode_nat hσ₂, decode_nat he]]

private theorem sum_field {x : Bits} {ns : List ℕ} (h : bitDecode x = some ns) :
    decodeNat (firstFrame (Partition.reduceToSubsetSum x)) = ns.sum := by
  rw [Partition.reduceToSubsetSum, h]
  simp [Cslib.Complexity.Karp.encodeSS, decode_encodeNat]

private theorem checkRaw_eq {x w : Bits} {i : MinimumUltrametricTreeInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨M, K⟩ := i
  obtain ⟨N, X, R, E⟩ := c
  obtain ⟨hM, hK⟩ := decode_pair_fields hx
  obtain ⟨hN, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hX, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hR, hE⟩ := decode_pair_fields hw₂
  simp only [checkRaw, checkFields, check]
  rw [all2_decode hX (MaximumLeafSpanningTree.decode_shift hX hN)
      (Q := fun a b => decide (a < b)) fun u v a b hu hv =>
      MaximumLeafSpanningTree.natLtRaw_eq [] hu hv,
    frameCountEq_decode hX, frameCountEq_decode hM,
    allF_decode hM (Q := fun row => decide (row.length = decodeNat (firstFrame w)))
      fun p row hp => frameCountEq_decode hp _,
    wf_eq (i := (M, K)) hM hX,
    allF_decode hR (Q := recOk N (M, K)) fun ρw ρ hρ => recR_eq hN hM hρ,
    allF_decode hR (Q := fun ρ => R.all (pairOk ρ)) fun ρw ρ hρ =>
      allF_decode (P := pairR) (c := ρw) hR fun σw σ hσ => pairR_eq hρ hσ,
    allF_decode hX (Q := fun x => R.any (single x)) fun xw x hx' =>
      anyF_decode (P := singR) (c := xw) hR fun ρw ρ hρ => singR_eq hx' hρ,
    anyF_decode hR (Q := fun ρ => incl X ρ.1) fun ρw ρ hρ => by
      exact subR_eq hX (decode_pair_fields hρ).1,
    all2_decode hR hE (Q := fun ρ e => parentOk X R ρ e) fun ρw ew ρ e hρ he =>
      parR_eq hX hR hρ he,
    natLe_eq, plus_eq, sum_field hE, decode_nat hN, decode_nat hK]
  simp only [MaximumLeafSpanningTree.ascending, id, Bool.and_assoc]

private theorem verify_of_decode {x w : Bits} {i : MinimumUltrametricTreeInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

/-! ### The verifier is polynomial-time -/

section Poly

variable {f g k : Bits → Bits}

private theorem polyNatLe (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => natLe (f s) (g s) :=
  polyNotB (polyNatLt hg hf)

private theorem polyPlus (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => plus (f s) (g s) :=
  polyEncodeAdd hf hg

private theorem polyEnt (hf : IsPolyTime f) (hg : IsPolyTime g) (hk : IsPolyTime k) :
    IsPolyTime fun s => ent (f s) (g s) (k s) :=
  polyFrameAt hk (polyFrameAt hg hf)

private theorem polyNatEqFA : IsPolyTime fun s => natEq (firstFrame s) (afterFrame s) :=
  polyNatEq polyFirstFrame polyAfterFrame

private theorem polyMem (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => memR (f s) (g s) :=
  polyAnyF (P := natEq) polyNatEqFA hf hg

private theorem polySub (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => subR (f s) (g s) :=
  polyAllF (P := fun b x => memR x b) (polyMem polyAfterFrame polyFirstFrame) hg hf

private theorem polyApart (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => apartR (f s) (g s) :=
  polyAllF (P := fun b x => !memR x b) (polyNotB (polyMem polyAfterFrame polyFirstFrame)) hg hf

end Poly

private theorem polyWf3 : IsPolyTime fun s => wf3 (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact polyNatLe (polyEnt (hF.comp hF) (hF.comp (hA.comp hF)) hA)
    (polyPlus (polyEnt (hF.comp hF) (hF.comp (hA.comp hF)) (hF.comp (hA.comp hA)))
      (polyEnt (hF.comp hF) (hF.comp (hA.comp hA)) hA))

private theorem polyWf2 : IsPolyTime fun s => wf2 (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hD := StreamScan.polyDelimit
  have hM := hF.comp hF
  have ha := hF.comp (hA.comp hF)
  exact combine Bool.and (combine Bool.and
    (combine (fun a b => a == b) (polyNatEq ha hA) (polyNatEq (polyEnt hM ha hA) (polyConst [])))
    (polyNatEq (polyEnt hM ha hA) (polyEnt hM hA ha)))
    (polyAllF polyWf3 (StreamScan.polyAppend (StreamScan.polyAppend (hM.comp hD) (ha.comp hD)) hA)
      (hF.comp (hA.comp hA)))

private theorem polyWf1 : IsPolyTime fun s => wf1 (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hD := StreamScan.polyDelimit
  exact polyAllF polyWf2 (StreamScan.polyAppend (StreamScan.polyAppend ((hF.comp hF).comp hD)
    (hA.comp hD)) (hF.comp hA)) (hF.comp hA)

private theorem polyLeaf1 : IsPolyTime fun s => leaf1 (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hD := StreamScan.polyDelimit
  have hL2 : IsPolyTime fun s => leaf2 (firstFrame s) (afterFrame s) :=
    polyNatLe (polyEnt (hF.comp hF) (hF.comp (hA.comp hA)) hA) (hF.comp (hA.comp hF))
  exact polyAllF hL2 (StreamScan.polyAppend (StreamScan.polyAppend ((hF.comp hF).comp hD)
    ((hF.comp (hA.comp hF)).comp hD)) hA) (hF.comp (hA.comp hA))

private theorem polyRecR : IsPolyTime fun s => recR (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hD := StreamScan.polyDelimit
  exact combine Bool.and (combine Bool.and
    (polyAnyF (P := fun _ _ => natEq [] []) (polyNatEq (polyConst []) (polyConst []))
      (polyConst []) (hA.comp hF))
    (polyAllF (P := fun N a => natLt a N) (polyNatLt hA hF) (hF.comp hF) (hA.comp hF)))
    (polyAllF polyLeaf1 (StreamScan.polyAppend (StreamScan.polyAppend ((hF.comp hA).comp hD)
      ((hA.comp hA).comp hD)) (hA.comp hF)) (hA.comp hF))

private theorem polyPairR : IsPolyTime fun s => pairR (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have a := hF.comp hF
  have b := hA.comp hF
  have c := hF.comp hA
  have d := hA.comp hA
  exact combine Bool.and
    (combine Bool.or (combine Bool.or (polySub a b) (polySub b a)) (polyApart a b))
    (combine Bool.or (polyNotB (polySub a b))
      (combine Bool.and (polyNatLe c d) (combine Bool.or (polySub b a) (polyNatLt c d))))

private theorem polySingR : IsPolyTime fun s => singR (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.and (combine Bool.and (polyAnyF polyNatEqFA hF (hA.comp hF))
    (polyAllF polyNatEqFA hF (hA.comp hF))) (polyNatEq (hA.comp hA) (polyConst []))

private theorem polyParR : IsPolyTime fun s =>
    parR (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hP1 : IsPolyTime fun s => par1 (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and
      (polySub ((hF.comp hF).comp hF) (hA.comp hF))
      (polyNotB (polySub (hA.comp hF) ((hF.comp hF).comp hF))))
      (polyNatEq (hA.comp hA) (polyPlus ((hF.comp hF).comp hA) (hF.comp hA)))
  have hP2 : IsPolyTime fun s => par2 (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or
      (polyNotB (polySub ((hF.comp hF).comp hF) (hA.comp hF)))
      (polySub (hA.comp hF) ((hF.comp hF).comp hF)))
      (polyNatLe (polyPlus ((hF.comp hF).comp hA) (hF.comp hA)) (hA.comp hA))
  have hρe := polyPack (hA.comp hF) (hA.comp hA)
  exact combine Bool.and (combine Bool.or (polySub (hF.comp hF) ((hA.comp hF).comp hF))
    (polyAnyF hP1 hρe (hF.comp hA))) (polyAllF hP2 hρe (hF.comp hA))

private theorem polyCheckFields {M K N X R E : Bits → Bits} (hM : IsPolyTime M)
    (hK : IsPolyTime K) (hN : IsPolyTime N) (hX : IsPolyTime X) (hR : IsPolyTime R)
    (hE : IsPolyTime E) :
    IsPolyTime fun s => checkFields (M s) (K s) (N s) (X s) (R s) (E s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hD := StreamScan.polyDelimit
  have hNat : IsPolyTime fun s => MaximumLeafSpanningTree.natLtRaw (firstFrame s)
      (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatLt (hA.comp hF) (hA.comp hA)
  have hsum := (hE.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp hF
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (combine Bool.and
        (polyAll2 hNat (polyConst []) hX (StreamScan.polyAppend (hX.comp hA) (hN.comp hD)))
        (polyFrameCountEq hN hX)) (polyFrameCountEq hN hM))
        (polyAllF (P := frameCountEq) (polyFrameCountEq hF hA) hN hM))
      (polyAllF polyWf1 (polyPack hM hX) hX))
      (polyAllF polyRecR (polyPack hN hM) hR))
      (polyAllF (P := fun R ρ => allF pairR ρ R) (polyAllF polyPairR hA hF) hR hR))
      (polyAllF (P := fun R x => anyF singR x R) (polyAnyF polySingR hA hF) hR hX))
      (polyAnyF (P := fun X ρ => subR X (firstFrame ρ)) (polySub hF (hA.comp hF)) hX hR))
      (polyAll2 polyParR (polyPack hX hR) hR hE))
    (polyNatLe hsum (polyPlus hK hK))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hl := polyDecodable_list polyDecodable_nat
  have hinst : PolyDecodable MinimumUltrametricTreeInstance :=
    polyDecodable_prod (polyDecodable_list hl) polyDecodable_nat
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hl
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hl polyDecodable_nat)) hl))
  have hraw : IsPolyTime fun s => checkRaw (StreamScan.unframeBits (firstFrame s))
      (StreamScan.unframeBits (afterFrame s)) :=
    polyCheckFields (hx.comp hF) (hx.comp hA) (hw.comp hF) ((hw.comp hA).comp hF)
      (((hw.comp hA).comp hA).comp hF) (((hw.comp hA).comp hA).comp hA)
  have h := combine Bool.and (combine Bool.and (hinst _ hx) (hcert _ hw)) hraw
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### Certificate size and membership -/

private theorem length_nat_le {a m : ℕ} (h : a < 2 ^ m) : (bitEncode a).length ≤ m := by
  rw [BinaryNatEncoding.length_bitEncode]
  exact Nat.size_le.2 h

private theorem length_cert_le {c : Certificate} {n m : ℕ} (hnm : n ≤ m) (hN : c.1 = n)
    (hX : c.2.1 = List.range n) (hR : c.2.2.1.length ≤ n * (n + 1))
    (hE : c.2.2.2.length = c.2.2.1.length)
    (hρ : ∀ ρ ∈ c.2.2.1, ρ.1.length ≤ n ∧ (∀ a ∈ ρ.1, a < n) ∧ ρ.2 < 2 ^ m)
    (he : ∀ e ∈ c.2.2.2, e < 2 ^ m) : (bitEncode c).length ≤ 64 * (m + 1) ^ 4 := by
  obtain ⟨N, X, R, E⟩ := c
  simp only at hN hX hR hE hρ he
  subst hN hX
  have hlt : ∀ {a}, a < N → a < 2 ^ m := fun ha =>
    lt_of_lt_of_le ha (hnm.trans Nat.lt_two_pow_self.le)
  have h1 : (bitEncode N).length ≤ m := length_nat_le (lt_of_le_of_lt hnm Nat.lt_two_pow_self)
  have h2 := MaximumLeafSpanningTree.length_encode_list_le (List.range N) (B := m)
    fun a ha => length_nat_le (hlt (List.mem_range.1 ha))
  rw [List.length_range] at h2
  have hrec : ∀ ρ ∈ R, (bitEncode ρ).length ≤ 2 * (N * (2 * m + 1)) + 1 + m := fun ρ hρ' => by
    obtain ⟨h1, h2, h3⟩ := hρ ρ hρ'
    have hl := MaximumLeafSpanningTree.length_encode_list_le ρ.1 (B := m)
      fun a ha => length_nat_le (hlt (h2 a ha))
    have hd := length_nat_le h3
    change (delimit (bitEncode ρ.1) ++ bitEncode ρ.2).length ≤ _
    rw [List.length_append, length_delimit]
    have : ρ.1.length * (2 * m + 1) ≤ N * (2 * m + 1) := Nat.mul_le_mul_right _ h1
    omega
  have h3 := MaximumLeafSpanningTree.length_encode_list_le R hrec
  have h4 := MaximumLeafSpanningTree.length_encode_list_le E (B := m)
    fun e he' => length_nat_le (he e he')
  change (delimit (bitEncode N) ++ (delimit (bitEncode (List.range N)) ++
    (delimit (bitEncode R) ++ bitEncode E))).length ≤ _
  simp only [List.length_append, length_delimit]
  have hRm : R.length ≤ m * (m + 1) := hR.trans (Nat.mul_le_mul hnm (by omega))
  have hb : N * (2 * m + 1) ≤ m * (2 * m + 1) := Nat.mul_le_mul_right _ hnm
  have hc : R.length * (2 * (2 * (N * (2 * m + 1)) + 1 + m) + 1) ≤
      m * (m + 1) * (2 * (2 * (m * (2 * m + 1)) + 1 + m) + 1) :=
    Nat.mul_le_mul hRm (by omega)
  have hd : E.length * (2 * m + 1) ≤ m * (m + 1) * (2 * m + 1) :=
    Nat.mul_le_mul (hE ▸ hRm) le_rfl
  have hpoly : 2 * m + 1 + (2 * (m * (2 * m + 1)) + 1 +
      (2 * (m * (m + 1) * (2 * (2 * (m * (2 * m + 1)) + 1 + m) + 1)) + 1 +
        m * (m + 1) * (2 * m + 1))) ≤ 64 * (m + 1) ^ 4 := by
    ring_nf
    nlinarith [Nat.zero_le m, Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)]
  omega

/-- **MINIMUM ULTRAMETRIC TREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumUltrametricTree_mem_NP :
    minimumUltrametricTreeDec ∈ Cslib.Complexity.NP := by
  -- A certificate `(N, X, R, E)` gives the number `N` of species, the species `X` in increasing
  -- order, a list `R` of records, each a cluster listed by its species together with a date, and
  -- a list `E` with one entry per record. The check `check` asks that the instance is well
  -- formed, that the clusters of the records form a hierarchy on the species whose dates are `0`
  -- at the leaves, increase along inclusion (strictly along proper inclusion) and bound the
  -- distances within each cluster, that for each non-root record (one not listing every species)
  -- its date plus its entry of `E` is the least date of a strictly larger record, so that this
  -- entry is twice the weight of the tree edge above it, and that the entries of `E`, the
  -- unconstrained entries of the root records included, sum to at most `2 K`. The verifier
  -- `verify` runs this check on the raw bit strings with the loops over frames of
  -- `Cslib.Complexity.PolynomialEncoding.FrameLoop`, and sums `E` with the first field of the
  -- PARTITION reduction `MetaMathlibExt.Complexity.NPComplete.Partition.reduceToSubsetSum`.
  classical
  refine ⟨Polynomial.C 64 * (Polynomial.X + 2) ^ 4, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumUltrametricTreeInstance) x with
  | none => simp [minimumUltrametricTreeDec, hx, verify]
  | some i =>
    simp only [minimumUltrametricTreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨hM, -⟩ := decode_pair_fields (show bitDecode x = some (i.1, i.2) from hx)
      have hFx : (firstFrame x).length ≤ x.length := by
        have := length_frames x
        omega
      have hT : ∀ a < i.1.length, ∀ b < i.1.length, entry i a b < 2 ^ (x.length + 1) := by
        intro a ha b hb
        have hrow : i.1[a] ∈ i.1 := List.getElem_mem ha
        have hb' : b < i.1[a].length := by rw [hw.2.1 _ hrow]; exact hb
        have he : entry i a b = i.1[a][b] := by
          unfold entry
          rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb']
        rw [he]
        have hs := KFacilityLocation.size_entry_le hM hrow (List.getElem_mem hb')
        exact Nat.size_le.1 (hs.trans (by omega))
      obtain ⟨c, hc, hN, hX, hR, hE, hρ, he⟩ := check_complete hw hf hT
      have hn : i.1.length ≤ x.length + 1 :=
        (Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le
          (show bitDecode x = some (i.1, i.2) from hx)).trans (Nat.le_succ _)
      refine ⟨bitEncode c, ?_, ?_⟩
      · have := length_cert_le hn hN hX hR hE hρ he
        simpa [show x.length + 1 + 1 = x.length + 2 by omega] using this
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MinimumUltrametricTree
