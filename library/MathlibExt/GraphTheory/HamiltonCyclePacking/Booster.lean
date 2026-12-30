/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Absorb
public import MathlibExt.GraphTheory.HamiltonCyclePacking.CloseUp

import MathlibExt.GraphTheory.HamiltonCyclePacking.HostHam
import Mathlib.Tactic

/-!
# Many pairs that close a longest path or make it longer
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

open Classical in
/- Two phases of rotations give a linear number of heads. Small sets of heads expand, and sets
with more than `M` heads are joined to all but `μ` pivots. -/
private theorem exists_head_set_large {V : Type*} [Finite V] {Q : V → V → Prop} {β τ : ℝ}
    {M μ m j : ℕ}
    (h1 : UpperPairs Q β τ) (hβ : 0 ≤ β) (hτ : 0 ≤ τ) {A : Set V} {U : Finset V}
    (hUA : ∀ p ∈ U, p ∈ A) {P₁ : List V} (hn₁ : P₁.Nodup) (hne : P₁ ≠ [])
    (hch : P₁.IsChain (NearActive U A)) (hhead : ∀ a, P₁.head? = some a → a ∈ A)
    (hdeg : ∀ (P' : List V) v, RotRev Q U A P₁ P' → P'.head? = some v → v ∈ A →
      m + 2 ≤ #{p ∈ U | p ∈ P₁ ∧ Q v p}) (hj : M < 2 ^ j) (hm : 5 * β * M + 6 * τ < m)
    (hbig : ∀ H : Finset V, M < #H → (∀ v ∈ H, v ∈ A) →
      #U ≤ #{p ∈ U | ∃ a ∈ H, Q a p} + μ) (hmiss : #{p ∈ U | p ∉ P₁} ≤ μ) :
    ∃ H : Finset V, #U ≤ 3 * #H + 2 * μ + 2 ∧ ∀ x ∈ H, ∃ P₂,
      RotRev Q U A P₁ P₂ ∧ P₂.IsChain (NearActive U A) ∧ P₂.head? = some x ∧
      P₂.getLast? = P₁.getLast? ∧ x ∈ A := by
  let := Fintype.ofFinite V
  have hEs : ∀ x y, NearActive U A x y → NearActive U A y x := fun x y h => ⟨h.2, h.1⟩
  set W : Finset V := {p ∈ U | Interior P₁ p} with hW
  have hrange : ∀ v, v ∈ headRange (W : Set V) P₁ → v ∈ A := by
    rintro v (h | h | ⟨p, hp, h⟩)
    · exact hhead v h
    · exact hUA v (mem_filter.mp h).1
    · exact (h.of_isChain hEs hch).1 (mem_filter.mp hp).1
  have hWU : (W : Set V) ⊆ U := fun p hp => (mem_filter.mp hp).1
  have hrev : ∀ i P₂, RotReach Q W P₁ i P₂ → RotRev Q U A P₁ P₂ := fun i P₂ h => by
    simpa using h.rotRev hWU hrange [] hne
  have hint : ∀ p ∈ W, ∃ u w, u ≠ w ∧ Consec P₁ u p ∧ Consec P₁ p w := fun p hp => by
    obtain ⟨u, w, h3, h4, h5, -⟩ := (mem_filter.mp hp).2.consec hn₁ (.inl (List.infix_refl _))
    exact ⟨u, w, h3, h4, h5⟩
  have hcount := card_rotHeads (Q := Q) (W := W) (κ := M) hn₁ hne hint
    (fun S hS hκ => h1.expand hβ hτ (m := m) (fun v hv => by
      obtain ⟨i, P', h7, h8⟩ := hS v hv
      have h3 := hdeg P' v (hrev i P' h7) h8 (hrange v (h7.head_mem v h8))
      have h4 := card_interior ({p ∈ U | Q v p} : Finset V) P₁
      have h5 : #{p ∈ ({p ∈ U | Q v p} : Finset V) | p ∈ P₁} = #{p ∈ U | p ∈ P₁ ∧ Q v p} := by
        congr 1; ext p
        simp only [mem_filter]
        tauto
      have h6 : #{p ∈ ({p ∈ U | Q v p} : Finset V) | Interior P₁ p} = #{p ∈ W | Q v p} := by
        congr 1; ext p
        simp only [hW, mem_filter]
        tauto
      omega) hκ hm) j
  have hlarge : M < #{a | a ∈ rotHeads Q W P₁ j} := by
    rcases hcount with h | h
    · exact hj.trans_le h
    · exact h
  have hmem : ∀ i a, a ∈ rotHeads Q W P₁ i → a ∈ A := fun i a ha => hrange a (rotHeads_subset ha)
  have h2 := hbig {a | a ∈ rotHeads Q W P₁ j} hlarge fun v hv => hmem j v (mem_filter.mp hv).2
  have h3 := card_pivots_le (Q := Q) hn₁ hint j
  have h4 : #{a | a ∈ rotHeads Q W P₁ j} ≤ #{a | a ∈ rotHeads Q W P₁ (j + 1)} :=
    card_le_card fun a ha => mem_filter.mpr
      ⟨mem_univ _, rotHeads_mono (by omega) (mem_filter.mp ha).2⟩
  have h5 : #{p ∈ U | ∃ a ∈ ({a | a ∈ rotHeads Q W P₁ j} : Finset V), Q a p} ≤
      #{p ∈ W | ∃ a ∈ rotHeads Q W P₁ j, Q a p} + 2 + #{p ∈ U | p ∉ P₁} := by
    have h6 := card_interior ({p ∈ U | ∃ a ∈ rotHeads Q W P₁ j, Q a p} : Finset V) P₁
    have h7 : #{p ∈ ({p ∈ U | ∃ a ∈ rotHeads Q W P₁ j, Q a p} : Finset V) | Interior P₁ p} =
        #{p ∈ W | ∃ a ∈ rotHeads Q W P₁ j, Q a p} := by
      congr 1; ext p
      simp only [hW, mem_filter]
      tauto
    have h8 : ({p ∈ U | ∃ a ∈ ({a | a ∈ rotHeads Q W P₁ j} : Finset V), Q a p} : Finset V) ⊆
        ({p ∈ ({p ∈ U | ∃ a ∈ rotHeads Q W P₁ j, Q a p} : Finset V) | p ∈ P₁} : Finset V) ∪
          ({p ∈ U | p ∉ P₁} : Finset V) := by
      intro p hp
      obtain ⟨h9, a, ha, hap⟩ := mem_filter.mp hp
      rw [mem_union, mem_filter, mem_filter, mem_filter]
      by_cases h10 : p ∈ P₁
      · exact .inl ⟨⟨h9, a, (mem_filter.mp ha).2, hap⟩, h10⟩
      · exact .inr ⟨h9, h10⟩
    have h9 := (card_le_card h8).trans (card_union_le _ _)
    omega
  refine ⟨({a | a ∈ rotHeads Q W P₁ (j + 1)} : Finset V), by omega, fun x hx => ?_⟩
  obtain ⟨i, -, P₂, hP₂, hx₂⟩ := (mem_filter.mp hx).2
  exact ⟨P₂, hrev i P₂ hP₂, hP₂.isChain hEs hch fun a p ha hp _ =>
    ⟨fun _ => hrange a ha, fun _ => hUA p (mem_filter.mp hp).1⟩, hx₂, hP₂.getLast?,
    hrange x (hP₂.head_mem x hx₂)⟩

variable {V : Type*} [Finite V] [DecidableEq V]

variable {σ : Equiv.Perm V} {Q : V → V → Prop} {A : Set V} {U Ds : Finset V}

omit [Finite V] in
/-- Enlarging the closing relation preserves a cycle path. -/
theorem CyclePath.mono_close {Qc Qc' : V → V → Prop} (h : ∀ x y, Qc x y → Qc' x y) {P : List V}
    (hP : CyclePath σ Q Qc A U Ds P) : CyclePath σ Q Qc' A U Ds P :=
  ⟨hP.nodup, hP.ne, hP.chain.imp fun x y h' => h'.imp id fun h2 =>
    ⟨h2.1, h2.2.1, h2.2.2.imp (h x y) (h y x)⟩, hP.head, hP.last, hP.inv, hP.keep, hP.count⟩

/-- A cyclic path of all vertices closed by a pair of `Z`. -/
def ClosedBy (σ : Equiv.Perm V) (Q : V → V → Prop) (A : Set V) (U Ds : Finset V)
    (Z : Finset (Sym2 V)) : Prop :=
  ∃ C, CyclePath σ Q (fun x y => s(x, y) ∈ Z) A U Ds C ∧ (∀ v, v ∈ C) ∧
    ∀ a b, C.head? = some a → C.getLast? = some b → s(a, b) ∈ Z

open Classical in
/-- Under the stated rotation and maximality hypotheses, at least `h² / 2` non-diagonal active
pairs individually permit closure or a cycle path meeting more designated vertices. -/
theorem exists_boosters {β τ : ℝ} {M μ m j h l : ℕ} (h1 : UpperPairs Q β τ) (hβ : 0 ≤ β)
    (hτ : 0 ≤ τ) (hσ : ∀ x, σ x ≠ x) (hUA : ∀ p ∈ U, p ∈ A ∧ σ p ∈ A ∧ σ⁻¹ p ∈ A)
    (hDs : ∀ v, ∃ x ∈ Ds, σ.SameCycle v x) (hDA : ∀ x ∈ Ds, x ∈ A ∧ σ x ∈ A)
    (hdeg : ∀ v ∈ A, m + 2 ≤ #{p ∈ U | Q v p}) (hj : M < 2 ^ j) (hm : 5 * β * M + 6 * τ < m)
    (hbig : ∀ H : Finset V, M < #H → (∀ v ∈ H, v ∈ A) →
      #U ≤ #{p ∈ U | ∃ a ∈ H, Q a p} + μ) (hmc : β * μ + 2 * τ < m) (hh : 3 * h + 2 * μ + 2 ≤ #U)
    {Z : Finset (Sym2 V)} {P : List V}
    (hP : CyclePath σ Q (fun x y => s(x, y) ∈ Z) A U Ds P)
    (hl : #{x ∈ Ds | x ∈ P} = l) (hmax : ∀ P', CyclePath σ Q (fun x y => s(x, y) ∈ Z) A U Ds P' →
      #{x ∈ Ds | x ∈ P'} ≤ l) :
    ∃ F : Finset (Sym2 V), h * h ≤ 2 * #F ∧ ∀ e ∈ F, ¬ e.IsDiag ∧ (∀ x ∈ e, x ∈ A) ∧
      (ClosedBy σ Q A U Ds (insert e Z) ∨ ∃ P',
        CyclePath σ Q (fun x y => s(x, y) ∈ insert e Z) A U Ds P' ∧
          l < #{x ∈ Ds | x ∈ P'}) := by
  have hcnt : ∀ P P' : List V, P'.Perm P → #{x ∈ Ds | x ∈ P'} = #{x ∈ Ds | x ∈ P} := by
    intro P P' h
    congr 1; ext x; simp only [mem_filter, h.mem_iff]
  have hUA' : ∀ p ∈ U, p ∈ A := fun p hp => (hUA p hp).1
  let Qc : V → V → Prop := fun x y => s(x, y) ∈ Z
  have hE : ∀ x y, UsePair σ Q Qc A x y → UsePair σ Q Qc A y x := fun x y h => h.symm
  have hnb : ∀ p ∈ U, ∀ s, UsePair σ Q Qc A s p → s ∈ A := by
    rintro p hp s ((h | h | h) | h)
    · have := (hUA p hp).2.2; rwa [h, perm_inv_apply] at this
    · rw [h]; exact (hUA p hp).2.1
    · exact h.1
    · exact h.1
  -- a longest path: heads, chains and neighbours
  have key : ∀ P₁, CyclePath σ Q Qc A U Ds P₁ → #{x ∈ Ds | x ∈ P₁} = l →
      P₁.IsChain (NearActive U A) ∧ #{p ∈ U | p ∉ P₁} ≤ μ ∧
      ∃ H : Finset V, h ≤ #H ∧ ∀ x ∈ H, ∃ P₂, RotRev Q U A P₁ P₂ ∧
        CyclePath σ Q Qc A U Ds P₂ ∧ P₂.head? = some x ∧ P₂.getLast? = P₁.getLast? := by
    intro P₁ hP₁ hl₁
    have hchain' : P₁.IsChain (NearActive U A) :=
      hP₁.chain.imp fun x y h => ⟨fun hy => hnb y hy x h, fun hx => hnb x hx y (hE _ _ h)⟩
    have hends : ∀ P' : List V, RotRev Q U A P₁ P' →
        (∀ a, P'.head? = some a → a ∈ A) ∧ (∀ b, P'.getLast? = some b → b ∈ A) := by
      intro P' hr
      refine (hr.invariant (I := fun R => R.IsChain (NearActive U A) ∧
        (∀ a, R.head? = some a → a ∈ A) ∧ (∀ b, R.getLast? = some b → b ∈ A))
        ⟨hchain', hP₁.head, hP₁.last⟩ (fun P₁ P₂ hP₁ hhead hstep => ⟨?_, ?_, ?_⟩)
        fun P₁ hP₁ => ⟨?_, ?_, ?_⟩).2
      · exact hstep.isChain (fun _ _ h => ⟨h.2, h.1⟩) hP₁.1 fun a p ha hp _ =>
          ⟨fun _ => hhead a ha, fun _ => hUA' p hp⟩
      · obtain ⟨l, z, p, l', a, rfl, -, hp, -, rfl⟩ := hstep
        intro b hb
        obtain rfl := Option.some.inj hb
        have h4 := (List.isChain_append.mp hP₁.1).2.1
        rw [List.isChain_cons_cons] at h4
        exact h4.1.1 hp
      · rw [hstep.getLast?]; exact hP₁.2.2
      · rw [List.isChain_reverse]; exact hP₁.1.imp fun _ _ h => ⟨h.2, h.1⟩
      · rw [List.head?_reverse]; exact hP₁.2.2
      · rw [List.getLast?_reverse]; exact hP₁.2.1
    have hrr : ∀ P', RotRev Q U A P₁ P' → CyclePath σ Q Qc A U Ds P' := fun P' hr =>
      hP₁.rotRev hUA' hr (hends P' hr).1 (hends P' hr).2
    have hon : ∀ (P' : List V) v, RotRev Q U A P₁ P' → P'.head? = some v →
        ∀ p ∈ U, Q v p → p ∈ P₁ := by
      intro P' v hr h5 p hp hvp
      by_contra hpP
      obtain ⟨P'', h10, -, h11⟩ := (hrr _ hr.rev).append hσ hDs (p := v) (y := p)
        (by rw [List.getLast?_reverse, h5]) (.inl hvp) (hUA p hp).1 (hUA p hp).2.1 (.inl hp)
        (by rw [List.mem_reverse, hr.perm.mem_iff]; exact hpP)
      have h12 := hmax P'' h10
      rw [hcnt P₁ _ (P'.reverse_perm.trans hr.perm)] at h11
      omega
    have hdegP : ∀ (P' : List V) v, RotRev Q U A P₁ P' → P'.head? = some v → v ∈ A →
        m + 2 ≤ #{p ∈ U | p ∈ P₁ ∧ Q v p} := by
      intro P' v hr h5 h6
      refine (hdeg v h6).trans (card_le_card fun p hp => ?_)
      obtain ⟨h9, h10⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨h9, hon P' v hr h5 p h9 h10, h10⟩
    -- few pivots are missed
    have hmiss : #{p ∈ U | p ∉ P₁} ≤ μ := by
      obtain ⟨H, hH, hH'⟩ := exists_head_set (M := M) (j := j) (m := m) h1 hβ hτ hUA' hP₁.nodup
        hP₁.ne hchain' hP₁.head (fun P' v h3 h4 h5 => by convert hdegP P' v h3 h4 h5) hj hm
      have h3 := hbig H hH fun v hv => by
        obtain ⟨i, -, P₂, -, -, -, -, h11⟩ := hH' v hv
        exact h11
      have h4 : Disjoint ({p ∈ U | ∃ a ∈ H, Q a p} : Finset V) ({p ∈ U | p ∉ P₁} : Finset V) := by
        rw [disjoint_left]
        intro p hp hp'
        obtain ⟨h5, a, ha, hap⟩ := mem_filter.mp hp
        obtain ⟨i, -, P₂, -, h9, -, h10, -⟩ := hH' a ha
        exact (mem_filter.mp hp').2 (hon P₂ a h9 h10 p h5 hap)
      have h5 := card_le_card (union_subset (filter_subset (fun p => ∃ a ∈ H, Q a p) U)
        (filter_subset (fun p => p ∉ P₁) U))
      rw [card_union_of_disjoint h4] at h5
      omega
    refine ⟨hchain', hmiss, ?_⟩
    obtain ⟨H, hH, hH'⟩ := exists_head_set_large h1 hβ hτ hUA' hP₁.nodup hP₁.ne hchain' hP₁.head
      (fun P' v h3 h4 h5 => by convert hdegP P' v h3 h4 h5) hj hm
      (fun H h3 h4 => by convert hbig H h3 h4) (by convert hmiss)
    refine ⟨H, by omega, fun x hx => ?_⟩
    obtain ⟨P₂, h3, -, h5, h6, -⟩ := hH' x hx
    exact ⟨P₂, h3, hrr P₂ h3, h5, h6⟩
  -- both ends are moved
  obtain ⟨-, -, H, hH, hH'⟩ := key P hP hl
  have hlen : ∀ P₂, RotRev Q U A P P₂ → #{x ∈ Ds | x ∈ P₂} = l := fun P₂ hr => by
    rw [hcnt P _ hr.perm, hl]
  have hsecond : ∀ a, ∃ Y : Finset V, a ∈ H → h ≤ #Y ∧ ∀ b ∈ Y, ∃ C,
      CyclePath σ Q Qc A U Ds C ∧ #{x ∈ Ds | x ∈ C} = l ∧
        C.head? = some b ∧ C.getLast? = some a := by
    intro a
    by_cases ha : a ∈ H
    · obtain ⟨P₂, h3, h4, h5, -⟩ := hH' a ha
      have h6 : CyclePath σ Q Qc A U Ds P₂.reverse := h4.rotRev hUA' (.rev .refl)
        (fun x hx => h4.last x (by rwa [List.head?_reverse] at hx))
        (fun x hx => h4.head x (by rwa [List.getLast?_reverse] at hx))
      have h7 : #{x ∈ Ds | x ∈ P₂.reverse} = l := by
        rw [hcnt P₂ _ P₂.reverse_perm]; exact hlen P₂ h3
      obtain ⟨-, -, Y, hY, hY'⟩ := key _ h6 h7
      refine ⟨Y, fun _ => ⟨hY, fun b hb => ?_⟩⟩
      obtain ⟨C, c1, c2, c3, c4⟩ := hY' b hb
      exact ⟨C, c2, by rw [hcnt _ _ c1.perm, h7], c3, by rw [c4, List.getLast?_reverse, h5]⟩
    · exact ⟨∅, fun h => absurd h ha⟩
  choose Y hY using hsecond
  -- the ends of such a path are different
  have hne : ∀ C, CyclePath σ Q Qc A U Ds C → ∀ a b, C.head? = some b → C.getLast? = some a →
      b ≠ a := by
    rintro C hC a b hb ha rfl
    obtain ⟨t, rfl⟩ : ∃ t, C = b :: t := by
      cases C with
      | nil => simp at hb
      | cons c t => exact ⟨t, by rw [Option.some.inj hb]⟩
    cases t with
    | nil =>
      have h3 := (hC.inv b).mp (by simp)
      rw [List.mem_singleton] at h3
      exact hσ b h3
    | cons c t =>
      rw [List.getLast?_cons_cons] at ha
      exact (List.nodup_cons.mp hC.nodup).1 (List.mem_of_getLast? ha)
  refine ⟨H.biUnion fun a => (Y a).image fun b => s(a, b), ?_, fun e he => ?_⟩
  · refine le_trans (Nat.mul_le_mul_right h hH) (card_star_pairs_le H Y h
      (fun a ha => (hY a ha).1) fun a ha b hb => ?_)
    exact mem_biUnion.mpr ⟨a, ha, mem_image_of_mem _ hb⟩
  · obtain ⟨a, ha, he⟩ := mem_biUnion.mp he
    obtain ⟨b, hb, rfl⟩ := mem_image.mp he
    obtain ⟨C, c1, c2, c3, c4⟩ := (hY a ha).2 b hb
    have hba := hne C c1 a b c3 c4
    refine ⟨fun h => hba (by simpa using h.symm), fun x hx => ?_, ?_⟩
    · rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact c1.last _ c4
      · exact c1.head _ c3
    · have hC : CyclePath σ Q (fun x y => s(x, y) ∈ insert s(a, b) Z) A U Ds C :=
        c1.mono_close fun x y h => mem_insert_of_mem h
      have hcl : ∀ a' b', C.head? = some a' → C.getLast? = some b' →
          s(a', b') ∈ insert s(a, b) Z := by
        intro a' b' ha' hb'
        rw [c3] at ha'; rw [c4] at hb'
        obtain rfl := Option.some.inj ha'
        obtain rfl := Option.some.inj hb'
        rw [Sym2.eq_swap]; exact mem_insert_self _ _
      by_cases hall : ∀ v, v ∈ C
      · exact .inl ⟨C, hC, hall, hcl⟩
      · right
        push Not at hall
        obtain ⟨v₀, hv₀⟩ := hall
        obtain ⟨x, hxD, hx⟩ := hDs v₀
        have hxC : x ∉ C := fun h => hv₀ ((mem_of_sameCycle hC.inv hx).mpr h)
        obtain ⟨-, hmiss, -⟩ := key C c1 c2
        set Zm : Finset V := {p ∈ U | p ∉ C} with hZm
        by_contra hno
        push Not at hno
        have hout : ∀ y, y ∉ C → y ∈ A → σ y ∈ A → (y ∈ U ∨ y ∈ Ds) → ∀ p ∈ U, Q y p →
            p ∉ C := by
          intro y hyP hyA hyA' hyU p hp hyp hpP
          obtain ⟨P', h10, -, h11⟩ := hC.open_append hσ hDs hUA hcl hpP hp hyp hyA hyA' hyU hyP
          have h12 := hno P' h10
          omega
        have hX : ∀ y ∈ insert x Zm, m + 2 ≤ #{p ∈ Zm | Q y p} := by
          intro y hy
          have h3 : y ∉ C ∧ y ∈ A ∧ σ y ∈ A ∧ (y ∈ U ∨ y ∈ Ds) := by
            rcases mem_insert.mp hy with rfl | hy
            · exact ⟨hxC, (hDA y hxD).1, (hDA y hxD).2, .inr hxD⟩
            · obtain ⟨h4, h5⟩ := mem_filter.mp hy
              exact ⟨h5, (hUA y h4).1, (hUA y h4).2.1, .inl h4⟩
          refine (hdeg y h3.2.1).trans (card_le_card fun p hp => ?_)
          obtain ⟨h9, h10⟩ := mem_filter.mp hp
          exact mem_filter.mpr ⟨mem_filter.mpr
            ⟨h9, hout y h3.1 h3.2.1 h3.2.2.1 h3.2.2.2 p h9 h10⟩, h10⟩
        have h4 : (m + 2) * #(insert x Zm) ≤ pairCount Q (insert x Zm) Zm := by
          rw [pairCount_eq_sum, mul_comm, ← smul_eq_mul, ← sum_const]
          exact sum_le_sum hX
        have h5 := h1 (insert x Zm) Zm
        have h6 : ((m : ℝ) + 2) * #(insert x Zm) ≤ pairCount Q (insert x Zm) Zm := by
          exact_mod_cast h4
        have h7 : (#Zm : ℝ) ≤ μ := by exact_mod_cast hmiss
        have h8 : (#Zm : ℝ) ≤ #(insert x Zm) := by
          exact_mod_cast card_le_card (subset_insert x Zm)
        have h9 : (0 : ℝ) < #(insert x Zm) := by
          exact_mod_cast card_pos.mpr ⟨x, mem_insert_self x Zm⟩
        have h10 : ((m : ℝ) + 2) * #(insert x Zm) ≤ (β * μ + 2 * τ) * #(insert x Zm) := by
          calc ((m : ℝ) + 2) * #(insert x Zm) ≤
              β * #(insert x Zm) * #Zm + τ * (#(insert x Zm) + #Zm) := h6.trans h5
            _ ≤ β * #(insert x Zm) * μ + τ * (#(insert x Zm) + #(insert x Zm)) := by gcongr
            _ = _ := by ring
        have h11 := le_of_mul_le_mul_right h10 h9
        linarith

end MathlibExt.GraphTheory.HamiltonCyclePacking
