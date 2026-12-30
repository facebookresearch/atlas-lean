/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelValue
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Classification of negative potentials

Away from a common singleton, an arm can draw more than three half-units only at
one of the ends of a broken side. A pair draws at most four, and a single short leaf
at most five. An arm with no common leaf at its tip draws nothing.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {D E S L M U V : Finset X} {x d a b : X} {m n : ℕ}

def CommonLeaf (D E : Finset X) : Prop := ∃ x, D = {x} ∧ E = {x}

def Light (T T' : UnrootedBinaryTree X) (D E : Finset X) : Prop :=
  (∃ d x a b, Front T T' d x a b D E ∧ D = {d}) ∨
  (∃ d x a b, D = {d} ∧ E = {d, x} ∧ SingleFront T T' x d a b)

theorem Light.burden (h : Light T T' D E) : Burden T T' D E := by
  rcases h with ⟨d, x, a, b, f, -⟩ | h
  · exact .inl ⟨d, x, a, b, f⟩
  · exact .inr h

theorem EndPair.away (h : EndPair T T' x a b) (hX : 3 < Fintype.card X)
    (hd : d ≠ x) (hs : {d,x} ∈ edgeSplits T') : d ∉ ({b,a,x} : Finset X) := by
  have hnot : ¬ Finset.univ ⊆ ({b,a,x} : Finset X) := by
    intro he
    have := (Finset.card_le_card he).trans Finset.card_le_three
    rw [Finset.card_univ] at this
    omega
  obtain ⟨z, -, hz⟩ := Finset.not_subset.mp hnot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz ⊢
  refine ⟨?_, ?_, hd⟩
  · rintro rfl
    exact not_four hs h.pair (by simp : d ∈ ({d,x} : Finset X)) (by simp)
      (by simp : x ∈ ({d,x} : Finset X)) (by simp [h.xa, h.xb])
      (by simp [h.ab, h.xa.symm] : a ∉ ({d,x} : Finset X)) (by simp)
      (by simp [hz] : z ∉ ({d,x} : Finset X)) (by simp [hz])
  · rintro rfl
    exact not_four hs h.pair (by simp : d ∈ ({d,x} : Finset X)) (by simp)
      (by simp : x ∈ ({d,x} : Finset X)) (by simp [h.xa, h.xb])
      (by simp [h.ab.symm, h.xb.symm] : b ∉ ({d,x} : Finset X)) (by simp)
      (by simp [hz] : z ∉ ({d,x} : Finset X)) (by simp [hz])

theorem cost_one (hX : 5 < Fintype.card X) (hd : d ∉ S) (he : insert d S ∈ edgeSplits T')
    (h : rate T' T S < 2) : Light T T' {d} (insert d S) := by
  have hS : 1 < Sᶜ.card := by
    obtain ⟨y, hy⟩ := compl_nonempty_of_mem_edgeSplits he
    simp only [Finset.mem_compl, Finset.mem_insert, not_or] at hy
    exact Finset.one_lt_card_iff.mpr
      ⟨y, d, Finset.mem_compl.mpr hy.2, Finset.mem_compl.mpr hd, hy.1⟩
  by_cases h₁ : Heavy T' T Sᶜ
  · obtain ⟨x,a,b,hg⟩ := h₁
    have hf := hg.front (Finset.mem_compl.mpr hd) (by simpa using he)
    exact .inl ⟨d, x, a, b, by simpa using hf, rfl⟩
  by_cases h₂ : S.card = 1
  · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp h₂
    rw [rate_at_leaf (by omega)] at h
    have hh : EndAt T T' x := by
      by_contra hn
      unfold singleRate at h
      split_ifs at h <;> omega
    obtain ⟨a,b,hg⟩ := hh
    exact .inr ⟨d,x,a,b,rfl,rfl,hg,hg.away (by omega) (by simpa using hd) he,he⟩
  simp only [rate, h₂, show Sᶜ.card ≠ 1 by omega, ↓reduceIte, interiorRate, h₁] at h
  split_ifs at h <;> omega

theorem cost_two (hX : 5 < Fintype.card X) (hn : BasicReduced T T')
    (h : Strip T T' ∅ M D E 2) (hm : M ≠ ∅) :
    4 ≤ rate T' T M ∨ (rate T' T M = 3 ∧ Burden T T' D E) := by
  cases h with | step d h hd hd' he he' =>
  cases h with | step x h hx hx' hf hf' =>
  cases h with | base _ hM _ =>
  have g : PairGate T T' M x d := ⟨hx', hd', by rw [Finset.pair_comm]; exact he,
    hM (Finset.nonempty_iff_ne_empty.mpr hm) ⟨x, Finset.mem_compl.mpr hx'⟩, hf', fun _ _ => he'⟩
  rcases g.payment hn.flip (by omega) with hl | ⟨hr, a, b, hg⟩
  · exact .inl hl
  have hf := hg.front (by simpa using g : PairGate T T' Mᶜᶜ x d)
  refine .inr ⟨hr, .inl ⟨d,x,a,b,?_⟩⟩
  simpa [Finset.pair_comm x d] using hf

theorem cost_three (hn : BasicReduced T T') (h : Strip T T' ∅ M D E 3) (hm : M ≠ ∅) :
    rate T' T M = 6 := by
  cases h with | step b h hb hb' he he' =>
  cases h with | step a h ha ha' hf hf' =>
  cases h with | step x h hx hx' hg hg' =>
  cases h with | base _ hM _ =>
  have hh : Heavy T' T M := ⟨x,a,b,hx',ha',hb',hf,he,
    hM (Finset.nonempty_iff_ne_empty.mpr hm) ⟨x, Finset.mem_compl.mpr hx'⟩, hg', hf',
    fun _ _ => he'⟩
  exact hh.rate_eq hn.flip

theorem Strip.both_empty (h : Strip T T' ∅ ∅ D E n) (ha : Aligned T T' D E)
    (hn : NoCherry T T') : CommonLeaf D E := by
  cases n with
  | zero => cases h; obtain ⟨z, hz⟩ := ha.inside; simp at hz
  | succ n =>
    cases h with | step x h hx hx' he he' =>
    cases n with
    | zero => cases h; exact ⟨x, rfl, rfl⟩
    | succ n =>
      have aux : ∀ {i : ℕ} {U V : Finset X}, Strip T T' ∅ ∅ U V i →
          2 ≤ i → False := by
        intro i U V hu
        induction hu with
        | base => omega
        | @step Y Z m y hy hy₀ hy₁ hy₂ hy₃ ih =>
          intro h₀
          by_cases hi : 2 ≤ m
          · exact ih hi
          obtain rfl : m = 1 := by omega
          cases hy with | step z hz _ _ _ _ =>
          cases hz
          exact hn y z (fun e => hy₀ (by simp [e])) hy₂ hy₃
      exact (aux (.step x h hx hx' he he') (by omega)).elim

theorem value_interior (hn : BasicReduced T T') (ha : Aligned T T' D E)
    (h : Strip T T' L M D E n) (hl : L ≠ ∅) (hm : M ≠ ∅) : -(n : ℤ) ≤ value T T' D E := by
  obtain ⟨U, V, m, h'⟩ := ha.compl.strip
  rw [value_strip hn.cherry h h']
  have h₀ : adjustment T T' L M (n + m) = 0 := by simp [adjustment, hl, hm]
  rw [h₀]
  omega

theorem value_thin (hn : BasicReduced T T') (ha : Aligned T T' D E)
    (h : Strip T T' L M D E n) (ht : Thin D E n) : -1 ≤ value T T' D E := by
  obtain ⟨rfl, hd, he⟩ := ht
  have hh := h.card
  exact value_interior hn ha h (Finset.card_pos.mp (by omega)).ne_empty
    (Finset.card_pos.mp (by omega)).ne_empty

theorem value_no_run (hn : BasicReduced T T') (ha : Aligned T T' D E)
    (h : Strip T T' L M D E 0) : 0 ≤ value T T' D E := by
  cases h with | base h₁ h₂ hn' =>
  exact value_interior hn ha (.base h₁ h₂ hn') (nonempty_of_mem_edgeSplits ha.left).ne_empty
    (nonempty_of_mem_edgeSplits ha.right).ne_empty

theorem value_terminal (hX : 5 < Fintype.card X) (hn : BasicReduced T T')
    (ha : Aligned T T' D E) (h : Strip T T' ∅ M D E n) (hm : M ≠ ∅)
    (hl : value T T' D E < -3) :
    (-5 ≤ value T T' D E ∧ Light T T' D E) ∨ (-4 ≤ value T T' D E ∧ Burden T T' D E) := by
  obtain ⟨U, V, m, h'⟩ := ha.compl.strip
  have hbound := h.pair_bound h' hn.chain
  have heq := value_strip hn.cherry h h'
  have he : adjustment T T' ∅ M (n + m) = n + m + 3 - rate T' T M := by simp [adjustment, hm]
  rw [he] at heq
  have hn' : 0 < n := by
    have := (nonempty_of_mem_edgeSplits ha.left).card_pos
    have := h.card.1
    rw [Finset.card_empty] at this
    omega
  have hcost : rate T' T M < 2 * n := by omega
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl
  · have hh : Light T T' D E := by
      cases h with | step d h _ hd _ he =>
      cases h
      exact cost_one hX hd he (by omega)
    exact .inl ⟨by omega, hh⟩
  · have hh := cost_two hX hn h hm
    exact .inr ⟨by omega, hh.resolve_left (by omega) |>.2⟩
  · have := cost_three hn h hm; omega

theorem value_low (hX : 5 < Fintype.card X) (hn : BasicReduced T T')
    (ha : Aligned T T' D E) (hc : ¬ CommonLeaf D E) (hl : value T T' D E < -3) :
    -5 ≤ value T T' D E ∧ (Burden T T' D E ∨ Burden T' T E D) ∧
    (value T T' D E < -4 → Light T T' D E ∨ Light T' T E D) := by
  obtain ⟨L, M, n, h⟩ := ha.strip
  by_cases hL : L = ∅
  · subst L
    have hM : M ≠ ∅ := by rintro rfl; exact hc (h.both_empty ha hn.cherry)
    rcases value_terminal hX hn ha h hM hl with ⟨hh, h₁⟩ | ⟨hh, h₁⟩
    · exact ⟨hh, .inl h₁.burden, fun _ => .inl h₁⟩
    · exact ⟨by omega, .inl h₁, by omega⟩
  by_cases hM : M = ∅
  · subst M
    have he := value_flip ha hn
    rcases value_terminal hX hn.flip ha.flip h.flip hL (by omega) with ⟨hh, h₁⟩ | ⟨hh, h₁⟩
    · exact ⟨by omega, .inr h₁.burden, fun _ => .inr h₁⟩
    · exact ⟨by omega, .inr h₁, by omega⟩
  have := value_interior hn ha h hL hM
  have := h.run.le_three hn.chain
  omega

end WantedExt.Biology.TBRKernelWanted.Kernel
