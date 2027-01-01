/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.MSCWeakClosure
import CSLibExt.Computability.Decidability.Reductions
import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Data.List.OfFn

/-!
# Tests for weak closure of message sequence charts

Check the two FIFO buffers and the empty language. For two processes and one message symbol,
require positive square lengths locally, with the first process only sending to the second and
the second only receiving from the first. This tests that weak realizability allows languages
which no product with finite state sets accepts exactly.
-/

namespace CSLibExtTest.ComputerScience.MSCWeakClosure

open Cslib.MessageSequenceCharts

example : BufferRun [] [] [.send false true 0, .send false true 1,
    .receive false true 0, .receive false true 1] :=
  .send (.send (.transfer (.transfer (.receive (.receive .done)))))

example : ¬ BufferRun [] [] [.send false true 0, .receive false true 1] := by
  intro h
  cases h with
  | send h => cases h with
    | transfer h => cases h

example : WeaklyRealizable (∅ : Set (MSC Bool Unit)) := by
  ext M
  refine ⟨False.elim, fun h => ?_⟩
  obtain ⟨_, hN, -⟩ := (weaklyImplies_iff _ M).mp h false
  exact hN

example {P A : Type*} [inst : Fintype P] (G : Graph P A) :
    G.WeaklyRealizable ↔ ∀ M : MSC P A, (∀ i, ∃ N ∈ G.mscs, N.view i = M.view i) → M ∈ G.mscs := by
  constructor
  · intro h M hm
    rw [show G.mscs = weakClosure G.mscs from h]
    exact (weaklyImplies_iff _ M).mpr hm
  · intro h
    apply Set.Subset.antisymm
    · exact fun M hM B hB => hB M hM
    · exact fun M hM => h M ((weaklyImplies_iff _ M).mp hM)

private def action : Bool → Label Bool Unit
  | false => .send false true ()
  | true => .receive false true ()

private abbrev copies (n : ℕ) : ChartData Bool Unit where
  Send := Fin n
  Receive := Fin n
  sendFintype := inferInstance
  receiveFintype := inferInstance
  matching := Equiv.refl _
  process := Sum.isRight
  label := action ∘ Sum.isRight
  processLE e f := e.isRight = f.isRight ∧ e.elim id id ≤ f.elim id id

private theorem copies_valid (n : ℕ) : (copies n).Valid := by
  have anti : ∀ e f : (copies n).Event, (copies n).processLE e f →
      (copies n).processLE f e → e = f := by
    rintro (e | e) (f | f) h h'
    · exact congrArg Sum.inl (le_antisymm h.2 h'.2)
    · exact Bool.false_ne_true h.1 |>.elim
    · exact Bool.false_ne_true h.1.symm |>.elim
    · exact congrArg Sum.inr (le_antisymm h.2 h'.2)
  have mono : ∀ e f : (copies n).Event, (copies n).Causal e f →
      e.isRight ≤ f.isRight ∧ e.elim id id ≤ f.elim id id := by
    intro e f h
    induction h with
    | single h =>
      rcases h with h | ⟨s, rfl, rfl⟩
      · exact ⟨le_of_eq h.1, h.2⟩
      · exact ⟨Bool.false_le _, le_rfl⟩
    | tail _ h ih =>
      rcases h with h | ⟨s, rfl, rfl⟩
      · exact ⟨ih.1.trans (le_of_eq h.1), ih.2.trans h.2⟩
      · exact ⟨Bool.le_true _, ih.2⟩
  refine { labels := fun _ => ⟨false, true, (), rfl, rfl, rfl, rfl⟩
           sameProcess := fun _ _ h => h.1
           reflexive := fun _ => ⟨rfl, le_rfl⟩
           transitive := fun _ _ _ h k => ⟨h.1.trans k.1, h.2.trans k.2⟩
           antisymmetric := anti
           total := fun e f h => (le_total (e.elim id id) (f.elim id id)).imp
             (fun he => ⟨h, he⟩) (fun hf => ⟨h.symm, hf⟩)
           partialOrder := ?_
           fifo := fun _ _ _ _ h => ⟨rfl, h.2⟩ }
  exact ⟨{ le := (copies n).Causal
           lt := fun e f => (copies n).Causal e f ∧ ¬ (copies n).Causal f e
           le_refl := fun _ => .single (.inl ⟨rfl, le_rfl⟩)
           le_trans := fun _ _ _ h k => h.trans k
           le_antisymm := fun e f h k => by
             have a := mono e f h
             have b := mono f e k
             exact anti e f ⟨le_antisymm a.1 b.1, a.2⟩ ⟨le_antisymm b.1 a.1, b.2⟩ },
    fun _ _ => Iff.rfl⟩

private noncomputable def scenario (n : ℕ) : MSC Bool Unit :=
  ⟨(copies n).linearizations, copies n, copies_valid n, rfl⟩

private theorem view_scenario (n : ℕ) (b : Bool) :
    (scenario n).view b = List.replicate n (action b) := by
  obtain ⟨x, hx⟩ := (scenario n).nonempty
  rw [← (scenario n).project_eq_view hx]
  change x ∈ (copies n).linearizations at hx
  obtain ⟨_, _, rank, _, rfl⟩ := hx
  let side : Fin n → (copies n).Event := if b then Sum.inr else Sum.inl
  have hinj : Function.Injective side := by
    cases b
    · exact Sum.inl_injective
    · exact Sum.inr_injective
  have perm : ((List.ofFn rank.symm).filter (fun e => decide (e.isRight = b))).Perm
      (List.ofFn side) := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_ofFn.mpr rank.symm.injective).filter _)
      (List.nodup_ofFn.mpr hinj)).mpr
    intro e
    have hm : e ∈ List.ofFn rank.symm := List.mem_ofFn.mpr (rank.symm.surjective e)
    rw [List.mem_filter, and_iff_right hm, decide_eq_true_eq, List.mem_ofFn]
    cases b <;> cases e <;> simp [side, Sum.isRight]
  have ha (i : Bool) : (action i).actor = i := by cases i <;> rfl
  have hl : (copies n).label ∘ side = fun _ => action b := by
    funext i; cases b <;> rfl
  apply List.perm_replicate.mp
  change ((List.ofFn ((copies n).label ∘ rank.symm)).filter _).Perm _
  rw [← List.map_ofFn, List.filter_map]
  simp only [Function.comp_def, ha]
  have hp := perm.map (copies n).label
  rw [List.map_ofFn, hl, List.ofFn_const] at hp
  exact hp

private def squares : Set (MSC Bool Unit) :=
  {M | ∀ b, ∃ k : ℕ, 0 < k ∧ M.view b = List.replicate (k * k) (action b)}

private theorem weaklyRealizable_squares : WeaklyRealizable squares := by
  ext M
  constructor
  · exact fun h B hB => hB M h
  · intro h b
    obtain ⟨N, hN, he⟩ := (weaklyImplies_iff squares M).mp h b
    rw [← he]
    exact hN b

private theorem mem_squares (n : ℕ) : scenario n ∈ squares ↔ ∃ k, 0 < k ∧ n = k * k := by
  constructor
  · intro h
    obtain ⟨k, hk, he⟩ := h false
    rw [view_scenario] at he
    exact ⟨k, hk, (List.replicate_inj.mp he).1⟩
  · rintro ⟨k, hk, rfl⟩ b
    exact ⟨k, hk, view_scenario _ b⟩

-- The two finite machines, restricted to their respective single letters, would recognize
-- positive square counts by intersection. Adding the empty word contradicts unary nonregularity.
private theorem squares_not_finiteState (B : Implementation Bool Unit)
    (hfin : ∀ b, Finite (B.State b)) : ¬ (∀ M, B.Accepts M ↔ M ∈ squares) := by
  classical
  intro h
  let T (b : Bool) := ((B.machine b).toDFA.comap (fun _ : Unit => action b)).accepts
  have reg (b : Bool) : (T b).IsRegular := by
    have := hfin b
    exact Language.isRegular_iff.mpr ⟨Set (B.State b), Fintype.ofFinite _, _, rfl⟩
  have localWord (w : List Unit) (b : Bool) :
      w ∈ T b ↔ (scenario w.length).view b ∈ (B.machine b).accepts := by
    rw [view_scenario, show T b = _ from DFA.accepts_comap _ _, NFA.toDFA_correct]
    change w.map (Function.const Unit (action b)) ∈ (B.machine b).accepts ↔ _
    rw [List.map_const]
  apply Cslib.Decidability.not_isRegular_unaryLang_squares
  have eq : Cslib.Decidability.unaryLang {n | ∃ k, n = k * k} = (T false ⊓ T true) + 1 := by
    ext w
    have hmem : scenario w.length ∈ squares ↔ w ∈ T false ⊓ T true := by
      rw [← h, B.accepts_iff, Bool.forall_bool, Language.mem_inf, localWord, localWord]
    rw [Language.mem_add, ← hmem, Language.mem_one, mem_squares]
    change (∃ k, w.length = k * k) ↔ _
    constructor
    · rintro ⟨k, hk⟩
      by_cases h0 : k = 0
      · right; simpa [h0] using hk
      · exact Or.inl ⟨k, Nat.pos_of_ne_zero h0, hk⟩
    · rintro (⟨k, -, hk⟩ | rfl)
      · exact ⟨k, hk⟩
      · exact ⟨0, rfl⟩
  rw [eq]
  exact ((reg false).inf (reg true)).add Cslib.Language.IsRegular.one

end CSLibExtTest.ComputerScience.MSCWeakClosure
