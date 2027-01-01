/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumUltrametricTreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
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
open Cslib.Complexity.PolynomialEncoding FrameLoop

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

/-- A laminar family of nonempty subsets of `Fin n` has at most `2 * n` members. -/
private theorem card_laminar_le {n : ℕ} {F : Finset (Finset (Fin n))}
    (hne : ∀ C ∈ F, C.Nonempty)
    (hlam : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) : F.card ≤ 2 * n := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨C, hC⟩
  · simp
  obtain ⟨H, hH, hFH⟩ :=
    Cslib.Bioinformatics.Phylogenetics.Splits.exists_isBinaryHierarchy_superset
      ((hne C hC).mono (Finset.subset_univ C)) (fun D hD => ⟨hne D hD, Finset.subset_univ D⟩) hlam
  have h := Cslib.Bioinformatics.Phylogenetics.Splits.IsBinaryHierarchy.card_add_one hH
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact (Finset.card_le_card hFH).trans (by omega)

/-! ### The check on decoded data -/

/-- A record `(C, d, e)`: a cluster `C`, listed by its leaves, its date `d` and an entry `e`. For
a non-root record (one not listing every species), `e` is twice the weight of the tree edge above
`C`: the date of its parent minus its own date. For a root record (one listing every species), `e`
is a placeholder, counted in the sum of the entries but constrained by no parent equation. A
certificate is a list of records. -/
private abbrev Rec := List ℕ × ℕ × ℕ

/-- Every entry of `a` occurs in `b`. -/
private def incl (a b : List ℕ) : Bool := a.all fun x => decide (x ∈ b)

/-- No entry of `a` occurs in `b`. -/
private def apart (a b : List ℕ) : Bool := a.all fun x => !decide (x ∈ b)

private theorem incl_eq_true {a b : List ℕ} : incl a b = true ↔ ∀ x ∈ a, x ∈ b := by
  simp [incl]

private theorem apart_eq_true {a b : List ℕ} : apart a b = true ↔ ∀ x ∈ a, x ∉ b := by
  simp [apart]

/-- The instance is well formed. -/
private def wfOk (i : MinimumUltrametricTreeInstance) : Bool :=
  decide (0 < i.1.length) && i.1.all (fun row => decide (row.length = i.1.length)) &&
    (List.range i.1.length).all fun a => (List.range i.1.length).all fun b =>
      decide (decide (a = b) = decide (entry i a b = 0)) && decide (entry i a b = entry i b a) &&
        (List.range i.1.length).all fun c => decide (entry i a c ≤ entry i a b + entry i b c)

/-- A record lists a nonempty set of species, at a date at least each of their distances. -/
private def recOk (i : MinimumUltrametricTreeInstance) (ρ : Rec) : Bool :=
  !ρ.1.isEmpty && ρ.1.all (fun a => decide (a < i.1.length)) &&
    ρ.1.all fun a => ρ.1.all fun b => decide (entry i a b ≤ ρ.2.1)

/-- The clusters of the records `ρ` and `σ` are nested or disjoint, and if the cluster of `ρ` is
contained in that of `σ`, then the date of `ρ` is at most that of `σ`, strictly so when the
containment is proper. The date test is thus for one direction only; `check` applies `pairOk`
to each pair of records in both orders. -/
private def pairOk (ρ σ : Rec) : Bool :=
  (incl ρ.1 σ.1 || incl σ.1 ρ.1 || apart ρ.1 σ.1) &&
    (!incl ρ.1 σ.1 || decide (ρ.2.1 ≤ σ.2.1) && (incl σ.1 ρ.1 || decide (ρ.2.1 < σ.2.1)))

/-- The record of the leaf `x`. -/
private def single (x : ℕ) (ρ : Rec) : Bool :=
  decide (x ∈ ρ.1) && ρ.1.all (fun a => decide (x = a)) && decide (ρ.2.1 = 0)

/-- The record `ρ` lists all of `X`, or its date plus its entry is the date of a record in `R`
with a strictly larger cluster; and its date plus its entry is at most the date of every record in
`R` with a strictly larger cluster. -/
private def parentOk (X : List ℕ) (R : List Rec) (ρ : Rec) : Bool :=
  (incl X ρ.1 ||
      R.any fun σ => incl ρ.1 σ.1 && !incl σ.1 ρ.1 && decide (σ.2.1 = ρ.2.1 + ρ.2.2)) &&
    R.all fun σ => !incl ρ.1 σ.1 || incl σ.1 ρ.1 || decide (ρ.2.1 + ρ.2.2 ≤ σ.2.1)

/-- The check of a certificate on a decoded instance. -/
private def check (i : MinimumUltrametricTreeInstance) (R : List Rec) : Bool :=
  wfOk i && R.all (recOk i) && R.all (fun ρ => R.all (pairOk ρ)) &&
    (List.range i.1.length).all (fun x => R.any (single x)) &&
    R.any (fun ρ => incl (List.range i.1.length) ρ.1) &&
    R.all (parentOk (List.range i.1.length) R) &&
    decide ((R.map fun ρ => ρ.2.2).sum ≤ i.2 + i.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyCheck :
    PolyRaw fun z : MinimumUltrametricTreeInstance × List Rec => check z.1 z.2 := by
  unfold check wfOk recOk pairOk single parentOk apart incl entry
  fun_prop

private theorem wfOk_eq_true {i : MinimumUltrametricTreeInstance} :
    wfOk i = true ↔ WellFormed i := by
  simp [wfOk, WellFormed, and_assoc]

private theorem recOk_eq_true {i : MinimumUltrametricTreeInstance} {ρ : Rec} :
    recOk i ρ = true ↔ ρ.1 ≠ [] ∧ (∀ a ∈ ρ.1, a < i.1.length) ∧
      ∀ a ∈ ρ.1, ∀ b ∈ ρ.1, entry i a b ≤ ρ.2.1 := by
  simp [recOk, and_assoc]

private theorem pairOk_eq_true {ρ σ : Rec} : pairOk ρ σ = true ↔
    (incl ρ.1 σ.1 = true ∨ incl σ.1 ρ.1 = true ∨ apart ρ.1 σ.1 = true) ∧
      (incl ρ.1 σ.1 = true → ρ.2.1 ≤ σ.2.1 ∧ (incl σ.1 ρ.1 = true ∨ ρ.2.1 < σ.2.1)) := by
  unfold pairOk
  cases incl ρ.1 σ.1 <;> cases incl σ.1 ρ.1 <;> cases apart ρ.1 σ.1 <;> simp

private theorem single_eq_true {x : ℕ} {ρ : Rec} :
    single x ρ = true ↔ x ∈ ρ.1 ∧ (∀ a ∈ ρ.1, x = a) ∧ ρ.2.1 = 0 := by
  simp [single, and_assoc]

private theorem parentOk_eq_true {X : List ℕ} {R : List Rec} {ρ : Rec} :
    parentOk X R ρ = true ↔
      (incl X ρ.1 = true ∨
        ∃ σ ∈ R, incl ρ.1 σ.1 = true ∧ incl σ.1 ρ.1 = false ∧ σ.2.1 = ρ.2.1 + ρ.2.2) ∧
        ∀ σ ∈ R, incl ρ.1 σ.1 = true → incl σ.1 ρ.1 = false → ρ.2.1 + ρ.2.2 ≤ σ.2.1 := by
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

/-- **Soundness.** A passing certificate gives a well-formed instance and a dated hierarchy
meeting the bound. -/
private theorem check_sound {i : MinimumUltrametricTreeInstance} {R : List Rec}
    (h : check i R = true) : WellFormed i ∧ MinimumUltrametricTreeFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    List.mem_range, wfOk_eq_true, recOk_eq_true, pairOk_eq_true, single_eq_true,
    parentOk_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hw, hrec⟩, hpair⟩, hsing⟩, hroot⟩, hpar⟩, hsum⟩ := h
  refine ⟨hw, ?_⟩
  have hlt : ∀ ρ ∈ R, ∀ a ∈ ρ.1, a < i.1.length := fun ρ hρ => (hrec ρ hρ).2.1
  have huniv : ∀ ρ : Rec, incl (List.range i.1.length) ρ.1 = true →
      toFin i.1.length ρ.1 = Finset.univ := fun ρ hs => Finset.eq_univ_iff_forall.2 fun x =>
    mem_toFin.2 (incl_eq_true.1 hs x.val (List.mem_range.2 x.isLt))
  let H : Finset (Finset (Fin i.1.length)) := (R.map fun ρ => toFin i.1.length ρ.1).toFinset
  have memH : ∀ {C}, C ∈ H ↔ ∃ ρ ∈ R, toFin i.1.length ρ.1 = C := by simp [H]
  have hmono : ∀ ρ ∈ R, ∀ σ ∈ R, toFin i.1.length ρ.1 ⊆ toFin i.1.length σ.1 →
      ρ.2.1 ≤ σ.2.1 ∧ (toFin i.1.length ρ.1 ⊂ toFin i.1.length σ.1 → ρ.2.1 < σ.2.1) := by
    intro ρ hρ σ hσ hsub
    obtain ⟨hle, hor⟩ := (hpair ρ hρ σ hσ).2 ((incl_iff (hlt ρ hρ)).2 hsub)
    exact ⟨hle, fun hss => hor.resolve_left fun h' => hss.2 ((incl_iff (hlt σ hσ)).1 h')⟩
  -- a record of each cluster, and its date
  choose! r hrR hrC using fun C (hC : C ∈ H) => memH.1 hC
  let hd : Finset (Fin i.1.length) → ℝ := fun C => (r C).2.1
  have hdate : ∀ ρ ∈ R, hd (toFin i.1.length ρ.1) = ρ.2.1 := by
    intro ρ hρ
    have hH := memH.2 ⟨ρ, hρ, rfl⟩
    exact congrArg Nat.cast (le_antisymm (hmono _ (hrR _ hH) ρ hρ (hrC _ hH).le).1
      (hmono ρ hρ _ (hrR _ hH) (hrC _ hH).ge).1)
  have hlam : ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
    intro A hA B hB
    obtain ⟨ρ, hρ, rfl⟩ := memH.1 hA
    obtain ⟨σ, hσ, rfl⟩ := memH.1 hB
    rw [← incl_iff (hlt ρ hρ), ← incl_iff (hlt σ hσ), ← apart_iff (hlt ρ hρ)]
    exact (hpair ρ hρ σ hσ).1
  have hne : ∀ C ∈ H, C.Nonempty := by
    intro C hC
    obtain ⟨ρ, hρ, rfl⟩ := memH.1 hC
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hrec ρ hρ).1
    exact ⟨⟨a, hlt ρ hρ a ha⟩, mem_toFin.2 ha⟩
  have hsingH : ∀ x : Fin i.1.length, ∃ σ ∈ R, toFin i.1.length σ.1 = {x} ∧ σ.2.1 = 0 := by
    intro x
    obtain ⟨σ, hσ, hx, hall, h0⟩ := hsing x.val x.isLt
    refine ⟨σ, hσ, Finset.ext fun y => ?_, h0⟩
    rw [mem_toFin, Finset.mem_singleton]
    exact ⟨fun hy => (Fin.ext (hall _ hy)).symm, fun hy => hy ▸ hx⟩
  have hHier : IsHierarchy Finset.univ H := by
    refine ⟨?_, fun C hC => ⟨hne C hC, Finset.subset_univ C⟩, fun x _ => ?_, hlam⟩
    · obtain ⟨ρ, hρ, hs⟩ := hroot
      exact memH.2 ⟨ρ, hρ, huniv ρ hs⟩
    · obtain ⟨σ, hσ, he, -⟩ := hsingH x
      exact memH.2 ⟨σ, hσ, he⟩
  have hssu : ∀ {C : Finset (Fin i.1.length)}, C ≠ Finset.univ → C ⊂ Finset.univ := fun hCu =>
    Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, hCu⟩
  refine ⟨H, hd, above H, hHier, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨σ, hσ, he, h0⟩ := hsingH x
    rw [← he, hdate σ hσ, h0, Nat.cast_zero]
  · intro C hC D hD hCD
    obtain ⟨ρ, hρ, rfl⟩ := memH.1 hC
    obtain ⟨σ, hσ, rfl⟩ := memH.1 hD
    rw [hdate ρ hρ, hdate σ hσ]
    exact_mod_cast (hmono ρ hρ σ hσ hCD.subset).2 hCD
  · intro C hC hCu
    exact above_spec hlam (hne C hC) hHier.1 (hssu hCu)
  · intro x y _ C hC hx hy _
    obtain ⟨ρ, hρ, rfl⟩ := memH.1 hC
    rw [hdate ρ hρ]
    exact_mod_cast (hrec ρ hρ).2.2 _ (mem_toFin.1 hx) _ (mem_toFin.1 hy)
  -- the weight: the entry of the record of a non-root cluster is its edge length
  have hparE : ∀ C ∈ H.erase Finset.univ, hd (above H C) - hd C = (r C).2.2 := by
    intro C hC
    obtain ⟨hCu, hCH⟩ := Finset.mem_erase.1 hC
    have hρ := hrR C hCH
    have hρC := hrC C hCH
    obtain ⟨hleft, hall⟩ := hpar _ hρ
    obtain ⟨σ, hσ, hs1, hs2, hσe⟩ := hleft.resolve_left fun hs => hCu (hρC ▸ huniv _ hs)
    obtain ⟨hA, hCA, hAmin⟩ := above_spec hlam (hne _ hCH) hHier.1 (hssu hCu)
    have hτ := hrR _ hA
    have hτA := hrC _ hA
    have hσ' : above H C ⊆ toFin i.1.length σ.1 := by
      refine hAmin _ (memH.2 ⟨σ, hσ, rfl⟩) ⟨hρC ▸ (incl_iff (hlt _ hρ)).1 hs1, fun h' => ?_⟩
      rw [(incl_iff (hlt σ hσ)).2 (hρC.symm ▸ h')] at hs2
      exact Bool.noConfusion hs2
    have h1 := (hmono _ hτ σ hσ (hτA.symm ▸ hσ')).1
    have h2 := hall _ hτ ((incl_iff (hlt _ hρ)).2 (by rw [hρC, hτA]; exact hCA.subset))
      (Bool.eq_false_iff.2 fun h' => hCA.2 (by
        have := (incl_iff (hlt _ hτ)).1 h'
        rwa [hρC, hτA] at this))
    have h3 : (r (above H C)).2.1 = (r C).2.1 + (r C).2.2 := by omega
    simp only [hd, h3, Nat.cast_add, add_sub_cancel_left]
  have hinj : Set.InjOn r ↑(H.erase Finset.univ) := fun C hC D hD he => by
    rw [← hrC C (Finset.mem_of_mem_erase hC), ← hrC D (Finset.mem_of_mem_erase hD), he]
  have hle : ∑ C ∈ H.erase Finset.univ, (r C).2.2 ≤ i.2 + i.2 := by
    refine le_trans ?_ hsum
    rw [← Finset.sum_image (g := r) (f := fun ρ => ρ.2.2) hinj]
    refine (Finset.sum_le_sum_of_subset (t := R.dedup.toFinset) fun ρ hρ => ?_).trans ?_
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hρ
      simpa using hrR C (Finset.mem_of_mem_erase hC)
    · rw [List.sum_toFinset _ R.nodup_dedup]
      exact ((List.dedup_sublist R).map _).sum_le_sum fun _ _ => Nat.zero_le _
  have hle' : (∑ C ∈ H.erase Finset.univ, ((r C).2.2 : ℝ)) ≤ i.2 + i.2 := by
    exact_mod_cast hle
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_congr rfl hparE]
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

/-- **Completeness.** A well-formed feasible instance with `n` species whose matrix entries are
below `T` has a passing certificate of at most `2 n` records, each listing at most `n` species
below `n`, with its date and its entry below `T`. -/
-- Lowering the date of each cluster to the largest distance within it keeps every condition and
-- does not increase the total weight, since each cluster that is not a leaf is the parent of
-- some cluster. Merging each cluster dated like its parent into the parent then restores
-- strictly increasing dates without increasing the total weight.
private theorem check_complete {i : MinimumUltrametricTreeInstance} (hw : WellFormed i)
    (hf : MinimumUltrametricTreeFeasible i) {T : ℕ}
    (hT : ∀ a b, entry i a b < T) :
    ∃ R : List Rec, check i R = true ∧ R.length ≤ 2 * i.1.length ∧
      ∀ ρ ∈ R, ρ.1.length ≤ i.1.length ∧ (∀ a ∈ ρ.1, a < i.1.length) ∧ ρ.2.1 < T ∧ ρ.2.2 < T := by
  obtain ⟨H, h, par, hH, h0, hlt, hpar, hleaf, hsum⟩ := hf
  have hmet := hw.2.2
  obtain ⟨hHuniv, hHne, hHsing, hHlam⟩ := hH
  let g : Finset (Fin i.1.length) → ℕ := fun C => (C ×ˢ C).sup fun p => entry i p.1 p.2
  have g_mono : ∀ {C D : Finset (Fin i.1.length)}, C ⊆ D → g C ≤ g D := fun hCD =>
    Finset.sup_mono (Finset.product_subset_product hCD hCD)
  have le_g : ∀ {C : Finset (Fin i.1.length)} {x y : Fin i.1.length}, x ∈ C → y ∈ C →
      entry i x y ≤ g C := fun {C x y} hx hy => by
    exact Finset.le_sup (f := fun p : Fin i.1.length × Fin i.1.length => entry i p.1 p.2)
      (b := (x, y)) (Finset.mem_product.2 ⟨hx, hy⟩)
  have hT0 : 0 < T := (Nat.zero_le _).trans_lt (hT 0 0)
  have g_lt : ∀ C, g C < T := fun C => (Finset.sup_lt_iff hT0).2 fun p _ => hT _ _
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
  let w : Finset (Fin i.1.length) → ℕ := fun C =>
    if C = Finset.univ then 0 else g (above H₂ C) - g C
  let rc : Finset (Fin i.1.length) → Rec := fun C => (C.toList.map Fin.val, g C, w C)
  have hrecL : ∀ {ρ}, ρ ∈ L.map rc ↔ ∃ C ∈ H₂, rc C = ρ := by
    intro ρ
    simp only [L, List.mem_map, Finset.mem_toList]
  have hw_le : ∀ C ∈ H₂, C ≠ Finset.univ → g C ≤ g (above H₂ C) := fun C hC hCu =>
    g_mono (hspec₂ C hC hCu).2.1.subset
  have hsC : ∀ C D : Finset (Fin i.1.length), incl (rc C).1 (rc D).1 = true ↔ C ⊆ D := by
    intro C D
    rw [incl_iff (n := i.1.length) lt_of_mem_toList, toFin_toList, toFin_toList]
  have hroot : incl (List.range i.1.length) (rc Finset.univ).1 = true :=
    incl_eq_true.2 fun a ha => List.mem_map.2
      ⟨⟨a, List.mem_range.1 ha⟩, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩
  refine ⟨L.map rc, ?_, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
      List.mem_range, wfOk_eq_true, recOk_eq_true, pairOk_eq_true, single_eq_true,
      parentOk_eq_true]
    refine ⟨⟨⟨⟨⟨⟨hw, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro ρ hρ
      obtain ⟨C, hC, rfl⟩ := hrecL.1 hρ
      refine ⟨?_, lt_of_mem_toList, ?_⟩
      · simpa [rc, ← Finset.nonempty_iff_ne_empty] using (hHne C (hH₂H hC)).1
      · intro a ha b hb
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
        exact le_g (Finset.mem_toList.1 hx) (Finset.mem_toList.1 hy)
    · intro ρ hρ σ hσ
      obtain ⟨C, hC, rfl⟩ := hrecL.1 hρ
      obtain ⟨D, hD, rfl⟩ := hrecL.1 hσ
      rw [hsC, hsC, apart_iff (n := i.1.length) lt_of_mem_toList, toFin_toList, toFin_toList]
      refine ⟨hlam₂ C hC D hD, fun hs => ⟨g_mono hs, ?_⟩⟩
      exact (em (D ⊆ C)).imp_right fun h' => hstrict₂ C hC D hD ⟨hs, h'⟩
    · intro x hx
      refine ⟨rc {⟨x, hx⟩}, hrecL.2 ⟨_, hsing₂ _, rfl⟩, ?_, ?_, g_single _⟩ <;> simp [rc]
    · exact ⟨rc Finset.univ, hrecL.2 ⟨_, huniv₂, rfl⟩, hroot⟩
    · intro ρ hρ
      obtain ⟨C, hC₂, rfl⟩ := hrecL.1 hρ
      refine ⟨?_, ?_⟩
      · by_cases hCu : C = Finset.univ
        · exact Or.inl (hCu ▸ hroot)
        · right
          obtain ⟨hA, hCA, -⟩ := hspec₂ C hC₂ hCu
          refine ⟨rc (above H₂ C), hrecL.2 ⟨_, hA, rfl⟩, (hsC _ _).2 hCA.subset,
            Bool.eq_false_iff.2 (mt (hsC _ _).1 hCA.2), ?_⟩
          simp only [rc, w, hCu, ↓reduceIte]
          have := hw_le C hC₂ hCu
          omega
      · intro σ hσ hs1 hs2
        obtain ⟨D, hD, rfl⟩ := hrecL.1 hσ
        have hCD : C ⊆ D := (hsC C D).1 hs1
        have hDC : ¬ D ⊆ C := mt (hsC D C).2 (Bool.eq_false_iff.1 hs2)
        have hCu : C ≠ Finset.univ := fun hu => hDC (hu ▸ Finset.subset_univ D)
        obtain ⟨-, -, hmin⟩ := hspec₂ C hC₂ hCu
        simp only [rc, w, hCu, ↓reduceIte]
        have h1 := hw_le C hC₂ hCu
        have h2 := g_mono (hmin D hD ⟨hCD, hDC⟩)
        omega
    · -- the total weight
      rw [List.map_map]
      change (H₂.toList.map w).sum ≤ _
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
  · simpa [L] using card_laminar_le (fun C hC => (hHne C (hH₂H hC)).1) hlam₂
  · intro ρ hρ
    obtain ⟨C, -, rfl⟩ := hrecL.1 hρ
    refine ⟨by simpa [rc] using C.card_le_univ, lt_of_mem_toList, g_lt C, ?_⟩
    simp only [rc, w]
    split_ifs
    · exact hT0
    · exact (Nat.sub_le _ _).trans_lt (g_lt _)

/-! ### Membership in NP -/

/-- **MINIMUM ULTRAMETRIC TREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumUltrametricTree_mem_NP :
    minimumUltrametricTreeDec ∈ Cslib.Complexity.NP := by
  -- A certificate is a list of records, each a cluster listed by its species together with a date
  -- and an entry. The check `check` asks that the instance is well formed, that the clusters of the
  -- records form a hierarchy on the species whose dates are `0` at the leaves, increase along
  -- inclusion (strictly along proper inclusion) and bound the distances within each cluster, that
  -- for each non-root record (one not listing every species) its date plus its entry is the least
  -- date of a strictly larger record, so that this entry is twice the weight of the tree edge above
  -- it, and that the entries, the unconstrained entries of the root records included, sum to at
  -- most `2 K`.
  have hl := polyCanonical_list polyCanonical_nat
  have hl' := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (α := MinimumUltrametricTreeInstance) (β := List Rec)
    (polyCanonical_prod (polyCanonical_list hl) polyCanonical_nat)
    (polyDecodable_prod (polyDecodable_list hl') polyDecodable_nat)
    (polyCanonical_list (polyCanonical_prod hl
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_list (polyDecodable_prod hl'
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (P := fun i => WellFormed i ∧ MinimumUltrametricTreeFeasible i) (fun x => ?_) polyCheck
    (fun _ _ => check_sound) (Polynomial.C 16 * (Polynomial.X + 1) ^ 3) fun i ⟨hw, hf⟩ => ?_
  · cases h : bitDecode (α := MinimumUltrametricTreeInstance) x <;>
      simp [minimumUltrametricTreeDec, h]
  · obtain ⟨m, hm⟩ : ∃ m, (bitEncode i).length = m := ⟨_, rfl⟩
    have hi := hm ▸ PolyRaw.length_encode_fst_le i
    have hn : i.1.length ≤ m := (PolyRaw.length_le_encode_list i.1).trans hi
    have hnat : ∀ {a : ℕ}, (bitEncode a).length ≤ m ↔ a < 2 ^ m := by
      intro a
      rw [BinaryNatEncoding.length_bitEncode, Nat.size_le]
    have hT : ∀ a b, entry i a b < 2 ^ m := fun a b => hnat.1 <|
      (PolyRaw.length_encode_getD_le (i.1.getD a []) b 0).trans
        ((PolyRaw.length_encode_getD_le i.1 a []).trans hi)
    obtain ⟨R, hc, hR, hρ⟩ := check_complete hw hf hT
    refine ⟨R, hc, ?_⟩
    have h := PolyRaw.length_encode_list_le R (2 * (m * (2 * m + 1)) + 3 * m + 2) fun ρ hρR => by
      obtain ⟨h1, h2, h3, h4⟩ := hρ ρ hρR
      have hC := (PolyRaw.length_encode_list_le ρ.1 m fun a ha =>
        hnat.2 ((h2 a ha).trans_le (hn.trans Nat.lt_two_pow_self.le))).trans
          (Nat.mul_le_mul_right _ (h1.trans hn))
      have hd := hnat.2 h3
      have he := hnat.2 h4
      rw [PolyRaw.length_encode_prod, PolyRaw.length_encode_prod]
      omega
    refine h.trans ((Nat.mul_le_mul_right _ (hR.trans (Nat.mul_le_mul_left 2 hn))).trans ?_)
    simp only [hm, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    ring_nf
    omega

end MetaMathlibExt.Complexity.NPComplete.MinimumUltrametricTree
