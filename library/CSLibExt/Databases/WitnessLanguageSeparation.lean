/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.RegexWithBinding
public import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Finset.Option

/-!
# Strict language separation for iterated bindings

For each `k`, the witness rₖ₊₁ (`witness a b k`) has level Fₖ₊₁ of the grammar of
`CSLibExt.Databases.RegexWithBinding` (`witness_inLevel`). When the letters
`a 0, …, a k, b 0, …, b k` are pairwise distinct and the set of data values is infinite, no
expression of level Eₖ₊₁ defines its data language, so some data language of level Fₖ₊₁ is not one
of level Eₖ₊₁.

## Main results

* `witness_language_separation_of_infinite`: the separation for any alphabet and any infinite set
  of data values.
* `witness_language_separation`: the separation under the source's assumptions, a finite alphabet
  and a countably infinite set of data values.

## Implementation notes

The proof is that of the source's mismatch lemma, by structural induction on the grammar instead
of through the automata of its §A.1. A block of level `m` is `(a m, d) u (b m, d)`, where `u` is a
row of `N` blocks of level `m - 1` (empty at level `0`), and all positions of a word carry distinct
letter–datum pairs. An expression `r` of level Eₘ₊₁ reading at least `bound r` consecutive blocks
of level `m`, or an expression of level Fₘ reading one whole block whose datum no free variable
holds, also accepts a word with a position `(b j, d')`, for a fresh datum `d'` and some `j ≤ k`,
but no position `(a j, d')`. Concatenation splits the row of blocks, and a binding reads one letter
and so spoils at most one block. An expression `r` of level Fₘ taken at level Eₘ₊₁ reads at least
`bound r` blocks, more than it has free variables; as the blocks have distinct data, one of them
has a datum that no free variable holds. Inside level Fₘ, a concatenation or iteration either
reads that whole block in one factor or cuts it; then the factor holding `b m` stays in its
denotation when `d` and `d'` are swapped, as no free variable holds either value. In every word of
the witness's language, each `b j` shares its datum with an `a j`, so the new word is not in it.

## References

* [M. Praveen and B. Srivathsan, *Nesting Depth of Operators in Graph Database Queries:
  Expressiveness Vs. Evaluation Complexity* (Definition 3.1, p. 4; Lemma 3.2, p. 5, proved in
  §A.2, pp. 14–15; Theorem 3.3, pp. 5–6)][praveen2016nesting]
-/

set_option autoImplicit false

namespace Cslib.Databases.REWB

open scoped Computability

/-! ### Renaming data values -/

private theorem holds_map {D : Type*} {σ : D → D} (hσ : Function.Injective σ)
    (ν : ℕ → Option D) (d : D) (c : Condition) :
    c.Holds (fun y => (ν y).map σ) (σ d) ↔ c.Holds ν d := by
  induction c with
  | equal x => exact (Option.map_injective hσ).eq_iff' rfl
  | unequal x => exact not_congr ((Option.map_injective hσ).eq_iff' rfl)
  | neg c ih => exact not_congr ih
  | conj c e hc he => exact and_congr hc he
  | disj c e hc he => exact or_congr hc he

/-- Denotations are equivariant under injective renamings of the data values. -/
private theorem map_mem_denote {α D : Type*} {σ : D → D} (hσ : Function.Injective σ)
    (r : Expr α) (ν : ℕ → Option D) (w : List (α × D)) (hw : w ∈ r.denote ν) :
    w.map (Prod.map id σ) ∈ r.denote (fun y => (ν y).map σ) := by
  induction r generalizing ν w with
  | epsilon =>
    obtain rfl : w = [] := hw
    rfl
  | letter c =>
    obtain ⟨e, rfl⟩ := hw
    exact ⟨σ e, rfl⟩
  | guard c cond =>
    obtain ⟨e, rfl, he⟩ := hw
    exact ⟨σ e, rfl, (holds_map hσ ν e cond).mpr he⟩
  | alt r s hr hs =>
    rcases hw with hw | hw
    · exact Or.inl (hr ν w hw)
    · exact Or.inr (hs ν w hw)
  | seq r s hr hs =>
    obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hw
    exact Language.mem_mul.mpr ⟨_, hr ν u hu, _, hs ν v hv, (List.map_append ..).symm⟩
  | star r hr =>
    obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp hw
    rw [List.map_flatten]
    refine Language.join_mem_kstar fun y hy => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    exact hr ν u (hL u hu)
  | bind c x r hr =>
    obtain ⟨e, v, rfl, hv⟩ := hw
    refine ⟨σ e, v.map (Prod.map id σ), rfl, ?_⟩
    have hval : (fun y => (Function.update ν x (some e) y).map σ) =
        Function.update (fun y => (ν y).map σ) x (some (σ e)) :=
      funext fun y => Function.apply_update (fun _ => Option.map σ) ν x (some e) y
    simpa only [hval] using hr _ v hv

/-- Swapping two data values that no free variable holds preserves the denotation. -/
private theorem swap_mem_denote {α D : Type*} [DecidableEq D] (r : Expr α)
    (ν : ℕ → Option D) (d d' : D) (hν : ∀ y ∈ r.freeVars, ν y ≠ some d ∧ ν y ≠ some d')
    (w : List (α × D)) (hw : w ∈ r.denote ν) :
    w.map (Prod.map id (Equiv.swap d d')) ∈ r.denote ν := by
  have hc : r.denote (fun y => (ν y).map (Equiv.swap d d')) = r.denote ν := by
    refine r.denote_congr _ ν fun y hy => ?_
    obtain ⟨h₁, h₂⟩ := hν y hy
    cases hy' : ν y with
    | none => rfl
    | some e =>
      rw [hy'] at h₁ h₂
      exact congrArg some (Equiv.swap_apply_of_ne_of_ne (fun h => h₁ (h ▸ rfl))
        (fun h => h₂ (h ▸ rfl)))
  exact hc ▸ map_mem_denote (Equiv.swap d d').injective r ν w hw

/-! ### Words and bounds -/

/-- Some position `(b j, d')` with `j ≤ k` occurs in `w`, but no position `(a j, d')` does. -/
private def Mismatch {α D : Type*} (a b : ℕ → α) (k : ℕ) (w : List (α × D)) (d' : D) : Prop :=
  ∃ j ≤ k, (b j, d') ∈ w ∧ (a j, d') ∉ w

private theorem Mismatch.append_right {α D : Type*} {a b : ℕ → α} {k : ℕ}
    {w v : List (α × D)} {d' : D} (h : Mismatch a b k w d') (hv : ∀ p ∈ v, p.2 ≠ d') :
    Mismatch a b k (w ++ v) d' := by
  obtain ⟨j, hj, hb, ha⟩ := h
  refine ⟨j, hj, List.mem_append_left _ hb, ?_⟩
  rw [List.mem_append, not_or]
  exact ⟨ha, fun h => hv _ h rfl⟩

private theorem Mismatch.append_left {α D : Type*} {a b : ℕ → α} {k : ℕ}
    {w v : List (α × D)} {d' : D} (h : Mismatch a b k w d') (hv : ∀ p ∈ v, p.2 ≠ d') :
    Mismatch a b k (v ++ w) d' := by
  obtain ⟨j, hj, hb, ha⟩ := h
  refine ⟨j, hj, List.mem_append_right _ hb, ?_⟩
  rw [List.mem_append, not_or]
  exact ⟨fun h => hv _ h rfl, ha⟩

/-- `Inner a b N m u`: `u` may sit between the letters `a m` and `b m` of a block of level `m`.
It is empty if `m = 0` and a row of `N` blocks of level `m - 1` otherwise. -/
private def Inner {α D : Type*} (a b : ℕ → α) (N : ℕ) : ℕ → List (α × D) → Prop
  | 0, u => u = []
  | m + 1, u => ∃ Bl : List (List (α × D)), u = Bl.flatten ∧ Bl.length = N ∧
      ∀ γ ∈ Bl, ∃ (d : D) (v : List (α × D)), γ = (a m, d) :: (v ++ [(b m, d)]) ∧
        Inner a b N m v

/-- A block of level `m`: `(a m, d) u (b m, d)` with `u` as in `Inner`. -/
private def IsBlock {α D : Type*} (a b : ℕ → α) (N m : ℕ) (γ : List (α × D)) : Prop :=
  ∃ (d : D) (u : List (α × D)), γ = (a m, d) :: (u ++ [(b m, d)]) ∧ Inner a b N m u

/-- A size bound exceeding the number of free variables and adding up along concatenation. -/
private def bound {α : Type*} : Expr α → ℕ
  | .epsilon | .letter _ => 1
  | .guard _ c => c.vars.card + 1
  | .alt r s | .seq r s => bound r + bound s
  | .star r => bound r
  | .bind _ _ r => bound r + 1

private theorem card_freeVars_lt_bound {α : Type*} (r : Expr α) :
    r.freeVars.card < bound r := by
  induction r with
  | epsilon | letter => simp [Expr.freeVars, bound]
  | guard _ c => simp [Expr.freeVars, bound]
  | alt r s hr hs | seq r s hr hs =>
    simp only [Expr.freeVars, bound]
    exact (Finset.card_union_le _ _).trans_lt (by omega)
  | star r hr => simpa [Expr.freeVars, bound] using hr
  | bind _ x r hr =>
    simp only [Expr.freeVars, bound]
    exact Finset.card_erase_le.trans_lt (by omega)

/-! ### Splitting words -/

private theorem split_three {β : Type*} {x u z W₁ W₂ : List β} {c₀ c₁ : β}
    (h : x ++ c₀ :: (u ++ c₁ :: z) = W₁ ++ W₂) :
    (∃ z₁, W₁ = x ++ c₀ :: (u ++ c₁ :: z₁) ∧ z = z₁ ++ W₂) ∨
    (∃ x₂, W₂ = x₂ ++ c₀ :: (u ++ c₁ :: z) ∧ x = W₁ ++ x₂) ∨ (c₀ ∈ W₁ ∧ c₁ ∈ W₂) := by
  rcases List.append_eq_append_iff.mp h with ⟨as, rfl, has⟩ | ⟨bs, rfl, rfl⟩
  · cases as with
    | nil => exact Or.inr (Or.inl ⟨[], by simpa using has.symm, by simp⟩)
    | cons a₀ as =>
      simp only [List.cons_append, List.cons.injEq] at has
      obtain ⟨rfl, has⟩ := has
      rcases List.append_eq_append_iff.mp has with ⟨cs, rfl, hcs⟩ | ⟨ds, rfl, rfl⟩
      · cases cs with
        | nil =>
          simp only [List.nil_append] at hcs
          exact Or.inr (Or.inr ⟨by simp, by simp [← hcs]⟩)
        | cons c cs =>
          simp only [List.cons_append, List.cons.injEq] at hcs
          obtain ⟨rfl, rfl⟩ := hcs
          exact Or.inl ⟨cs, by simp, rfl⟩
      · exact Or.inr (Or.inr ⟨by simp, by simp⟩)
  · exact Or.inr (Or.inl ⟨bs, rfl, rfl⟩)

private theorem split_blocks {β : Type*} {x z W₁ W₂ : List β} {Bl : List (List β)}
    (h : x ++ Bl.flatten ++ z = W₁ ++ W₂) :
    ∃ B₁ B₂ : List (List β), (∀ γ ∈ B₁, γ ∈ Bl) ∧ (∀ γ ∈ B₂, γ ∈ Bl) ∧
      Bl.length ≤ B₁.length + B₂.length + 1 ∧
      (∃ x₁ z₁, W₁ = x₁ ++ B₁.flatten ++ z₁) ∧ (∃ x₂ z₂, W₂ = x₂ ++ B₂.flatten ++ z₂) := by
  rw [List.append_assoc] at h
  rcases List.append_eq_append_iff.mp h with ⟨as, rfl, has⟩ | ⟨bs, rfl, rfl⟩
  · rcases List.append_eq_append_iff.mp has with ⟨cs, rfl, rfl⟩ | ⟨ds, hds, rfl⟩
    · exact ⟨Bl, [], fun γ h => h, fun γ h => by simp at h, by simp,
        ⟨x, cs, by simp⟩, ⟨W₂, [], by simp⟩⟩
    · rcases List.flatten_eq_append_iff.mp hds with
        ⟨B₁, B₂, rfl, rfl, rfl⟩ | ⟨B₁, bs, c, cs, B₂, rfl, rfl, rfl⟩
      · exact ⟨B₁, B₂, fun γ h => by simp [h], fun γ h => by simp [h], by simp,
          ⟨x, [], by simp⟩, ⟨[], z, by simp⟩⟩
      · exact ⟨B₁, B₂, fun γ h => by simp [h], fun γ h => by simp [h], by simp; omega,
          ⟨x, bs, by simp⟩, ⟨c :: cs, z, by simp⟩⟩
  · exact ⟨[], Bl, fun γ h => by simp at h, fun γ h => h, by simp,
      ⟨W₁, [], by simp⟩, ⟨bs, z, by simp⟩⟩

/-! ### Choosing a block whose datum no free variable holds -/

private theorem length_le_card {β D : Type*} (c : β) (S : Finset (Option D))
    (Bl : List (List (β × D))) (hnd : Bl.flatten.Nodup)
    (hBl : ∀ γ ∈ Bl, ∃ d : D, some d ∈ S ∧ ∃ t, γ = (c, d) :: t) : Bl.length ≤ S.card := by
  classical
  induction Bl generalizing S with
  | nil => simp
  | cons γ Bl ih =>
    obtain ⟨d, hdS, t, rfl⟩ := hBl _ List.mem_cons_self
    rw [List.flatten_cons, List.nodup_append] at hnd
    obtain ⟨-, hnd', hdisj⟩ := hnd
    have h := ih (S.erase (some d)) hnd' fun γ' hγ' => by
      obtain ⟨d', hd'S, t', rfl⟩ := hBl γ' (List.mem_cons_of_mem _ hγ')
      refine ⟨d', Finset.mem_erase.mpr ⟨fun h => ?_, hd'S⟩, t', rfl⟩
      cases h
      exact hdisj _ List.mem_cons_self _ (List.mem_flatten.mpr ⟨_, hγ', List.mem_cons_self⟩) rfl
    rw [Finset.card_erase_of_mem hdS] at h
    have := Finset.card_pos.mpr ⟨_, hdS⟩
    simp only [List.length_cons]
    omega

private theorem exists_good_block {α D : Type*} (a b : ℕ → α) (N m : ℕ) (s : Finset ℕ)
    (ν : ℕ → Option D) (Bl : List (List (α × D))) (hBl : ∀ γ ∈ Bl, IsBlock a b N m γ)
    (hnd : Bl.flatten.Nodup) (hlen : s.card < Bl.length) :
    ∃ γ ∈ Bl, ∃ (d : D) (u : List (α × D)), γ = (a m, d) :: (u ++ [(b m, d)]) ∧
      Inner a b N m u ∧ ∀ y ∈ s, ν y ≠ some d := by
  classical
  by_contra hcon
  have h₁ := length_le_card (a m) (s.image ν) Bl hnd fun γ hγ => by
    obtain ⟨d, u, rfl, hu⟩ := hBl γ hγ
    have : ∃ y ∈ s, ν y = some d := by
      by_contra hy
      exact hcon ⟨_, hγ, d, u, rfl, hu, fun y hys hyd => hy ⟨y, hys, hyd⟩⟩
    obtain ⟨y, hy, hyd⟩ := this
    exact ⟨d, Finset.mem_image.mpr ⟨y, hy, hyd⟩, _, rfl⟩
  have h₂ : (s.image ν).card ≤ s.card := Finset.card_image_le
  omega

/-! ### The mismatch lemma -/

/-- Concatenation inside an F-level: either one factor reads the whole chosen block, or the
block is cut, and then renaming its datum in the right factor creates the mismatch. -/
private theorem combine {α D : Type*} [DecidableEq D] {a b : ℕ → α} {k m : ℕ} (hm : m ≤ k)
    {P Q : Language (α × D)} {d d' : D} {x u z W₁ W₂ : List (α × D)}
    (hW : x ++ (a m, d) :: (u ++ (b m, d) :: z) = W₁ ++ W₂) (h₁ : W₁ ∈ P) (h₂ : W₂ ∈ Q)
    (hfr : ∀ p ∈ W₁ ++ W₂, p.2 ≠ d') (hnd : (W₁ ++ W₂).Nodup)
    (hP : ∀ z₁, W₁ = x ++ (a m, d) :: (u ++ (b m, d) :: z₁) → ∃ w ∈ P, Mismatch a b k w d')
    (hQ : ∀ x₂, W₂ = x₂ ++ (a m, d) :: (u ++ (b m, d) :: z) → ∃ w ∈ Q, Mismatch a b k w d')
    (hR : W₂.map (Prod.map id (Equiv.swap d d')) ∈ Q) :
    ∃ w₁ ∈ P, ∃ w₂ ∈ Q, Mismatch a b k (w₁ ++ w₂) d' := by
  rcases split_three hW with ⟨z₁, hz₁, -⟩ | ⟨x₂, hx₂, -⟩ | ⟨ha, hb⟩
  · obtain ⟨w, hw, hmis⟩ := hP z₁ hz₁
    exact ⟨w, hw, W₂, h₂, hmis.append_right fun p hp => hfr p (List.mem_append_right _ hp)⟩
  · obtain ⟨w, hw, hmis⟩ := hQ x₂ hx₂
    exact ⟨W₁, h₁, w, hw, hmis.append_left fun p hp => hfr p (List.mem_append_left _ hp)⟩
  · refine ⟨W₁, h₁, _, hR, m, hm,
      List.mem_append_right _ (List.mem_map.mpr ⟨_, hb, by simp⟩), ?_⟩
    rw [List.mem_append, not_or]
    refine ⟨fun h => hfr _ (List.mem_append_left _ h) rfl, fun h => ?_⟩
    obtain ⟨⟨c, e⟩, he, hce⟩ := List.mem_map.mp h
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hce
    obtain ⟨rfl, hce⟩ := hce
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at hce
    subst hce
    exact (List.nodup_append.mp hnd).2.2 _ ha _ he rfl

/-- The claim for an expression `r` of level Fₘ: a word without repeated pairs or the datum `d'`,
containing one whole block of level `m` whose datum `d` no free variable holds (nor `d'`), can be
changed into a mismatched word. -/
private def FClaim {α : Type*} (D : Type*) (a b : ℕ → α) (k m : ℕ) (r : Expr α) : Prop :=
  ∀ (ν : ℕ → Option D) (N : ℕ) (d d' : D) (x u z : List (α × D)), m ≤ k → bound r ≤ N →
    Inner a b N m u → x ++ (a m, d) :: (u ++ (b m, d) :: z) ∈ r.denote ν →
    (∀ y ∈ r.freeVars, ν y ≠ some d ∧ ν y ≠ some d') →
    (∀ p ∈ x ++ (a m, d) :: (u ++ (b m, d) :: z), p.2 ≠ d') →
    (x ++ (a m, d) :: (u ++ (b m, d) :: z)).Nodup → ∃ w ∈ r.denote ν, Mismatch a b k w d'

/-- The claim for an expression `r` of level Eₘ₊₁: a word without repeated pairs or the datum `d'`,
containing at least `bound r` consecutive blocks of level `m`, can be changed into a mismatched
word if no free variable holds `d'`. -/
private def EClaim {α : Type*} (D : Type*) (a b : ℕ → α) (k m : ℕ) (r : Expr α) : Prop :=
  ∀ (ν : ℕ → Option D) (N : ℕ) (d' : D) (x : List (α × D)) (Bl : List (List (α × D)))
    (z : List (α × D)), m ≤ k → bound r ≤ N → bound r ≤ Bl.length →
    (∀ γ ∈ Bl, IsBlock a b N m γ) → x ++ Bl.flatten ++ z ∈ r.denote ν →
    (∀ y ∈ r.freeVars, ν y ≠ some d') → (∀ p ∈ x ++ Bl.flatten ++ z, p.2 ≠ d') →
    (x ++ Bl.flatten ++ z).Nodup → ∃ w ∈ r.denote ν, Mismatch a b k w d'

private def Claim {α : Type*} (D : Type*) (a b : ℕ → α) (k : ℕ) : Tier → Expr α → Prop
  | .f m, r => FClaim D a b k m r
  | .e m, r => EClaim D a b k m r

private theorem claim {α : Type*} (D : Type*) (a b : ℕ → α) (k : ℕ) {t : Tier} {r : Expr α}
    (h : InLevel t r) : Claim D a b k t r := by
  classical
  induction h with
  | epsilon =>
    intro ν N d d' x u z _ _ _ hW
    have := congrArg List.length ((Language.mem_one _).mp hW)
    simp at this
  | letter c =>
    intro ν N d d' x u z _ _ _ hW
    obtain ⟨e, he⟩ := hW
    have := congrArg List.length he
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  | guard c cond =>
    intro ν N d d' x u z _ _ _ hW
    obtain ⟨e, he, -⟩ := hW
    have := congrArg List.length he
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  | @alt t r s _ _ ihr ihs =>
    cases t with
    | f m =>
      intro ν N d d' x u z hm hN hu hW hν hfr hnd
      simp only [bound] at hN
      rcases hW with hW | hW
      · obtain ⟨w, hw, hmis⟩ := ihr ν N d d' x u z hm (by omega) hu hW
          (fun y hy => hν y (Finset.mem_union_left _ hy)) hfr hnd
        exact ⟨w, Or.inl hw, hmis⟩
      · obtain ⟨w, hw, hmis⟩ := ihs ν N d d' x u z hm (by omega) hu hW
          (fun y hy => hν y (Finset.mem_union_right _ hy)) hfr hnd
        exact ⟨w, Or.inr hw, hmis⟩
    | e m =>
      intro ν N d' x Bl z hm hN hBl hBlB hW hν hfr hnd
      simp only [bound] at hN hBl
      rcases hW with hW | hW
      · obtain ⟨w, hw, hmis⟩ := ihr ν N d' x Bl z hm (by omega) (by omega) hBlB hW
          (fun y hy => hν y (Finset.mem_union_left _ hy)) hfr hnd
        exact ⟨w, Or.inl hw, hmis⟩
      · obtain ⟨w, hw, hmis⟩ := ihs ν N d' x Bl z hm (by omega) (by omega) hBlB hW
          (fun y hy => hν y (Finset.mem_union_right _ hy)) hfr hnd
        exact ⟨w, Or.inr hw, hmis⟩
  | @seq t r s _ _ ihr ihs =>
    cases t with
    | f m =>
      intro ν N d d' x u z hm hN hu hW hν hfr hnd
      simp only [bound] at hN
      obtain ⟨W₁, h₁, W₂, h₂, hW₁₂⟩ := Language.mem_mul.mp hW
      rw [← hW₁₂] at hfr hnd
      have hν₁ : ∀ y ∈ r.freeVars, ν y ≠ some d ∧ ν y ≠ some d' :=
        fun y hy => hν y (Finset.mem_union_left _ hy)
      have hν₂ : ∀ y ∈ s.freeVars, ν y ≠ some d ∧ ν y ≠ some d' :=
        fun y hy => hν y (Finset.mem_union_right _ hy)
      obtain ⟨w₁, hw₁, w₂, hw₂, hmis⟩ := combine hm hW₁₂.symm h₁ h₂ hfr hnd
        (fun z₁ hz₁ => by
          subst hz₁
          exact ihr ν N d d' x u z₁ hm (by omega) hu h₁ hν₁
            (fun p hp => hfr p (List.mem_append_left _ hp)) hnd.of_append_left)
        (fun x₂ hx₂ => by
          subst hx₂
          exact ihs ν N d d' x₂ u z hm (by omega) hu h₂ hν₂
            (fun p hp => hfr p (List.mem_append_right _ hp)) hnd.of_append_right)
        (swap_mem_denote s ν d d' hν₂ W₂ h₂)
      exact ⟨w₁ ++ w₂, Language.mem_mul.mpr ⟨w₁, hw₁, w₂, hw₂, rfl⟩, hmis⟩
    | e m =>
      intro ν N d' x Bl z hm hN hBl hBlB hW hν hfr hnd
      simp only [bound] at hN hBl
      obtain ⟨W₁, h₁, W₂, h₂, hW₁₂⟩ := Language.mem_mul.mp hW
      obtain ⟨B₁, B₂, hB₁, hB₂, hlen, ⟨x₁, z₁, rfl⟩, ⟨x₂, z₂, rfl⟩⟩ := split_blocks hW₁₂.symm
      rw [← hW₁₂] at hfr hnd
      by_cases hc : bound r ≤ B₁.length
      · obtain ⟨w, hw, hmis⟩ := ihr ν N d' x₁ B₁ z₁ hm (by omega) hc
          (fun γ hγ => hBlB γ (hB₁ γ hγ)) h₁ (fun y hy => hν y (Finset.mem_union_left _ hy))
          (fun p hp => hfr p (List.mem_append_left _ hp)) hnd.of_append_left
        exact ⟨w ++ _, Language.mem_mul.mpr ⟨w, hw, _, h₂, rfl⟩,
          hmis.append_right fun p hp => hfr p (List.mem_append_right _ hp)⟩
      · obtain ⟨w, hw, hmis⟩ := ihs ν N d' x₂ B₂ z₂ hm (by omega) (by omega)
          (fun γ hγ => hBlB γ (hB₂ γ hγ)) h₂ (fun y hy => hν y (Finset.mem_union_right _ hy))
          (fun p hp => hfr p (List.mem_append_right _ hp)) hnd.of_append_right
        exact ⟨_ ++ w, Language.mem_mul.mpr ⟨_, h₁, w, hw, rfl⟩,
          hmis.append_left fun p hp => hfr p (List.mem_append_left _ hp)⟩
  | @star m g _ ihg =>
    intro ν N d d' x u z hm hN hu hW hν hfr hnd
    simp only [bound] at hN
    obtain ⟨L, hL, hLmem⟩ := Language.mem_kstar.mp hW
    rw [hL] at hfr hnd
    suffices H : ∀ (L : List (List (α × D))) (x z : List (α × D)), (∀ y ∈ L, y ∈ g.denote ν) →
        x ++ (a m, d) :: (u ++ (b m, d) :: z) = L.flatten → (∀ p ∈ L.flatten, p.2 ≠ d') →
        L.flatten.Nodup → ∃ w ∈ (g.denote ν)∗, Mismatch a b k w d' from
      H L x z hLmem hL hfr hnd
    intro L
    induction L with
    | nil => intro x z _ h; simp at h
    | cons c L ihL =>
      intro x z hLmem hL hfr hnd
      rw [List.flatten_cons] at hL hfr hnd
      have hc : c ∈ g.denote ν := hLmem c List.mem_cons_self
      have hL' : ∀ y ∈ L, y ∈ g.denote ν := fun y hy => hLmem y (List.mem_cons_of_mem _ hy)
      obtain ⟨w₁, hw₁, w₂, hw₂, hmis⟩ := combine (Q := (g.denote ν)∗) hm hL hc
        (Language.join_mem_kstar hL') hfr hnd
        (fun z₁ hz₁ => by
          subst hz₁
          exact ihg ν N d d' x u z₁ hm hN hu hc hν
            (fun p hp => hfr p (List.mem_append_left _ hp)) hnd.of_append_left)
        (fun x₂ hx₂ => ihL x₂ z hL' hx₂.symm
          (fun p hp => hfr p (List.mem_append_right _ hp)) hnd.of_append_right)
        (swap_mem_denote (.star g) ν d d' hν _ (Language.join_mem_kstar hL'))
      obtain ⟨L₂, rfl, hL₂⟩ := Language.mem_kstar.mp hw₂
      refine ⟨w₁ ++ L₂.flatten, ?_, hmis⟩
      rw [← List.flatten_cons]
      refine Language.join_mem_kstar fun y hy => ?_
      rcases List.mem_cons.mp hy with rfl | hy
      exacts [hw₁, hL₂ y hy]
  | @bind m r c y _ ihr =>
    intro ν N d' x Bl z hm hN hBl hBlB hW hν hfr hnd
    simp only [bound] at hN hBl
    obtain ⟨e, V, hWV, hV⟩ := hW
    have he : e ≠ d' := fun h => hfr (c, e) (by rw [hWV]; exact List.mem_cons_self) h
    have hsub : ∀ p ∈ V, p ∈ x ++ Bl.flatten ++ z := fun p hp => by
      rw [hWV]; exact List.mem_cons_of_mem _ hp
    rw [hWV] at hnd
    have key : ∃ (x' : List (α × D)) (Bl' : List (List (α × D))),
        V = x' ++ Bl'.flatten ++ z ∧ bound r ≤ Bl'.length ∧ ∀ γ ∈ Bl', γ ∈ Bl := by
      cases x with
      | cons p x =>
        simp only [List.cons_append, List.cons.injEq] at hWV
        exact ⟨x, Bl, hWV.2.symm, by omega, fun γ h => h⟩
      | nil =>
        cases Bl with
        | nil => simp at hBl
        | cons γ Bl' =>
          obtain ⟨dγ, uγ, rfl, -⟩ := hBlB _ List.mem_cons_self
          simp only [List.nil_append, List.flatten_cons, List.cons_append,
            List.cons.injEq] at hWV
          refine ⟨uγ ++ [(b m, dγ)], Bl', hWV.2.symm, ?_, fun γ h => List.mem_cons_of_mem _ h⟩
          simp only [List.length_cons] at hBl
          omega
    obtain ⟨x', Bl', rfl, hlen, hBl'⟩ := key
    obtain ⟨w, hw, j, hj, hbj, haj⟩ := ihr (Function.update ν y (some e)) N d' x' Bl' z hm
      (by omega) hlen (fun γ hγ => hBlB γ (hBl' γ hγ)) hV
      (fun y' hy' => by
        by_cases hyy : y' = y
        · subst hyy
          rw [Function.update_self]
          exact fun h => he (Option.some.inj h)
        · rw [Function.update_of_ne hyy]
          exact hν y' (Finset.mem_erase.mpr ⟨hyy, hy'⟩))
      (fun p hp => hfr p (hsub p hp)) (List.nodup_cons.mp hnd).2
    refine ⟨(c, e) :: w, ⟨e, w, rfl, hw⟩, j, hj, List.mem_cons_of_mem _ hbj, ?_⟩
    rw [List.mem_cons, not_or]
    exact ⟨fun h => he (congrArg Prod.snd h).symm, haj⟩
  | @ofF m r _ ihr =>
    intro ν N d' x Bl z hm hN hBl hBlB hW hν hfr hnd
    obtain ⟨γ, hγ, d, u, rfl, hu, hd⟩ := exists_good_block a b N m r.freeVars ν Bl hBlB
      hnd.of_append_left.of_append_right ((card_freeVars_lt_bound r).trans_le hBl)
    obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hγ
    have hWeq : x ++ (B₁ ++ ((a m, d) :: (u ++ [(b m, d)])) :: B₂).flatten ++ z =
        (x ++ B₁.flatten) ++ (a m, d) :: (u ++ (b m, d) :: (B₂.flatten ++ z)) := by simp
    rw [hWeq] at hW hfr hnd
    exact ihr ν N d d' (x ++ B₁.flatten) u (B₂.flatten ++ z) hm hN hu hW
      (fun y hy => ⟨hd y hy, hν y hy⟩) hfr hnd
  | @ofE m r _ ihr =>
    intro ν N d d' x u z hm hN hu hW hν hfr hnd
    obtain ⟨Bl, rfl, hlen, hBl⟩ := hu
    have hWeq : x ++ (a (m + 1), d) :: (Bl.flatten ++ (b (m + 1), d) :: z) =
        (x ++ [(a (m + 1), d)]) ++ Bl.flatten ++ ((b (m + 1), d) :: z) := by simp
    rw [hWeq] at hW hfr hnd
    exact ihr ν N d' _ Bl _ (by omega) hN (by omega) hBl hW (fun y hy => (hν y hy).2) hfr hnd

/-! ### Words of the witness language -/

private theorem exists_list {β D : Type*} (P : List (β × D) → Prop)
    (hstep : ∀ F : Finset D, ∃ γ, P γ ∧ γ.Nodup ∧ ∀ p ∈ γ, p.2 ∉ F) (n : ℕ) (F : Finset D) :
    ∃ Bl : List (List (β × D)), Bl.length = n ∧ (∀ γ ∈ Bl, P γ) ∧ Bl.flatten.Nodup ∧
      ∀ p ∈ Bl.flatten, p.2 ∉ F := by
  classical
  induction n with
  | zero => exact ⟨[], rfl, by simp, List.nodup_nil, by simp⟩
  | succ n ih =>
    obtain ⟨Bl, hlen, hP, hnd, hF⟩ := ih
    obtain ⟨γ, hγP, hγnd, hγF⟩ := hstep (F ∪ (Bl.flatten.map Prod.snd).toFinset)
    refine ⟨γ :: Bl, by simp [hlen], ?_, ?_, ?_⟩
    · intro γ' h
      rcases List.mem_cons.mp h with rfl | h
      exacts [hγP, hP γ' h]
    · rw [List.flatten_cons, List.nodup_append]
      refine ⟨hγnd, hnd, fun p hp q hq hpq => hγF p hp ?_⟩
      subst hpq
      exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hq))
    · intro p hp
      rw [List.flatten_cons, List.mem_append] at hp
      rcases hp with hp | hp
      · exact fun h => hγF p hp (Finset.mem_union_left _ h)
      · exact hF p hp

/-- A row of `N` blocks of level `m` in the witness language, with pairwise distinct pairs and
data outside `F`: the source's word $u_{m+1,n}$, with `N` blocks per row in place of $n^2$. -/
private theorem exists_blocks {α D : Type*} [Infinite D] (a b : ℕ → α) (k N : ℕ)
    (hab : ∀ m ≤ k, a m ≠ b m) (m : ℕ) (hm : m ≤ k) (F : Finset D) :
    ∃ Bl : List (List (α × D)), Bl.length = N ∧ (∀ γ ∈ Bl, IsBlock a b N m γ) ∧
      (∀ ν, Bl.flatten ∈ (witness a b m).denote ν) ∧ Bl.flatten.Nodup ∧
      ∀ p ∈ Bl.flatten, p.2 ∉ F := by
  classical
  induction m generalizing F with
  | zero =>
    obtain ⟨Bl, hlen, hP, hnd, hF⟩ := exists_list (fun γ : List (α × D) =>
      IsBlock a b N 0 γ ∧ ∀ ν, γ ∈ (Expr.bind (a 0) 0 (.guard (b 0) (.equal 0))).denote ν)
      (fun F => by
        obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset F
        refine ⟨[(a 0, d), (b 0, d)], ⟨⟨d, [], rfl, rfl⟩, fun ν => ⟨d, _, rfl, d, rfl, ?_⟩⟩,
          ?_, ?_⟩
        · simp [Condition.Holds]
        · simp [hab 0 hm]
        · simpa using hd) N F
    exact ⟨Bl, hlen, fun γ h => (hP γ h).1,
      fun ν => Language.join_mem_kstar fun γ h => (hP γ h).2 ν, hnd, hF⟩
  | succ m ihm =>
    obtain ⟨Bl, hlen, hP, hnd, hF⟩ := exists_list (fun γ : List (α × D) =>
      IsBlock a b N (m + 1) γ ∧ ∀ ν, γ ∈ (Expr.bind (a (m + 1)) (m + 1)
        (.seq (witness a b m) (.guard (b (m + 1)) (.equal (m + 1))))).denote ν)
      (fun F => by
        obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset F
        obtain ⟨Bi, hilen, hiB, himem, hind, hiF⟩ := ihm (by omega) (insert d F)
        have hdi : ∀ p ∈ Bi.flatten, p.2 ≠ d := fun p hp h => hiF p hp (by simp [h])
        refine ⟨(a (m + 1), d) :: (Bi.flatten ++ [(b (m + 1), d)]),
          ⟨⟨d, Bi.flatten, rfl, Bi, rfl, hilen, hiB⟩, fun ν => ⟨d, _, rfl,
            Language.mem_mul.mpr ⟨_, himem _, _, ⟨d, rfl, ?_⟩, rfl⟩⟩⟩, ?_, ?_⟩
        · simp [Condition.Holds]
        · rw [List.nodup_cons, List.nodup_append]
          refine ⟨?_, hind, List.nodup_singleton _, ?_⟩
          · rw [List.mem_append, not_or]
            exact ⟨fun h => hdi _ h rfl, by simpa using hab (m + 1) hm⟩
          · intro p hp q hq hpq
            rw [List.mem_singleton] at hq
            subst hq
            exact hdi p hp (by rw [hpq])
        · intro p hp
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | hp | rfl
          · exact hd
          · exact fun h => hiF p hp (Finset.mem_insert_of_mem h)
          · exact hd) N F
    exact ⟨Bl, hlen, fun γ h => (hP γ h).1,
      fun ν => Language.join_mem_kstar fun γ h => (hP γ h).2 ν, hnd, hF⟩

/-- In a word of the witness language, every letter is some `a l` or `b l` with `l ≤ m`, and a
`b l` shares its datum with some `a l`. -/
private theorem witness_letters {α D : Type*} (a b : ℕ → α) (m : ℕ) (ν : ℕ → Option D)
    (w : List (α × D)) (hw : w ∈ (witness a b m).denote ν) :
    ∀ p ∈ w, ∃ l ≤ m, (p.1 = a l ∨ p.1 = b l) ∧ (p.1 = b l → (a l, p.2) ∈ w) := by
  induction m generalizing ν w with
  | zero =>
    intro p hp
    obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp hw
    obtain ⟨c, hc, hpc⟩ := List.mem_flatten.mp hp
    obtain ⟨e, v, rfl, e', rfl, he'⟩ := hL c hc
    have hsub : ∀ q ∈ (a 0, e) :: [(b 0, e')], q ∈ L.flatten :=
      fun q hq => List.mem_flatten.mpr ⟨_, hc, hq⟩
    simp only [Condition.Holds, Function.update_self, Option.some.injEq] at he'
    subst he'
    refine ⟨0, le_rfl, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
    rcases hpc with rfl | rfl
    · exact ⟨Or.inl rfl, fun _ => hsub _ List.mem_cons_self⟩
    · exact ⟨Or.inr rfl, fun _ => hsub _ List.mem_cons_self⟩
  | succ m ih =>
    intro p hp
    obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp hw
    obtain ⟨c, hc, hpc⟩ := List.mem_flatten.mp hp
    obtain ⟨e, v, rfl, hv⟩ := hL c hc
    obtain ⟨v₁, hv₁, v₂, ⟨e', rfl, he'⟩, rfl⟩ := Language.mem_mul.mp hv
    have hsub : ∀ q ∈ (a (m + 1), e) :: (v₁ ++ [(b (m + 1), e')]), q ∈ L.flatten :=
      fun q hq => List.mem_flatten.mpr ⟨_, hc, hq⟩
    simp only [Condition.Holds, Function.update_self, Option.some.injEq] at he'
    subst he'
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hpc
    rcases hpc with rfl | hpc | rfl
    · exact ⟨m + 1, le_rfl, Or.inl rfl, fun _ => hsub _ List.mem_cons_self⟩
    · obtain ⟨l, hl, h₁, h₂⟩ := ih _ v₁ hv₁ p hpc
      exact ⟨l, by omega, h₁,
        fun h => hsub _ (List.mem_cons_of_mem _ (List.mem_append_left _ (h₂ h)))⟩
    · exact ⟨m + 1, le_rfl, Or.inr rfl, fun _ => hsub _ List.mem_cons_self⟩

/-! ### The separation -/

/-- **Strict language separation for iterated bindings over any infinite data domain.** Let `α`
be an alphabet, finite or not, `D` an infinite set of data values, countable or not, and `k` a
natural number, and let $i = k + 1$. Let `a` and `b` be sequences of letters whose first `i`
values $a\,0, \dots, a\,k, b\,0, \dots, b\,k$ are pairwise distinct. Then no expression of level
Eᵢ denotes the same data language as the witness rᵢ ($\mathrm{witness}\ a\ b\ k$), even allowing
arbitrary additional variable names and compatible initial valuations. Only the first `i` values
of each sequence are used or required to be distinct.

The source assumes a finite alphabet and a countably infinite set of data values; dropping both
assumptions is derived here.

Source: [M. Praveen and B. Srivathsan, *Nesting Depth of Operators in Graph Database Queries:
Expressiveness Vs. Evaluation Complexity* (§2.1, p. 2, and Theorem 3.3,
pp. 5–6)][praveen2016nesting]. -/
public theorem witness_language_separation_of_infinite {α D : Type*} [Infinite D]
    (a b : ℕ → α) (k : ℕ)
    (hdistinct : Function.Injective (fun p : Bool × Fin (k + 1) =>
      if p.1 then a p.2.val else b p.2.val)) :
    ¬ ∃ r : Expr α, InLevel (.e k) r ∧ r.language D = (witness a b k).language D := by
  classical
  rintro ⟨r, hr, hlang⟩
  have hab : ∀ i ≤ k, ∀ j ≤ k, a i ≠ b j := fun i hi j hj h => by
    have := @hdistinct (true, ⟨i, by omega⟩) (false, ⟨j, by omega⟩) (by simpa using h)
    simp at this
  have hbb : ∀ i ≤ k, ∀ j ≤ k, b i = b j → i = j := fun i hi j hj h => by
    have := @hdistinct (false, ⟨i, by omega⟩) (false, ⟨j, by omega⟩) (by simpa using h)
    simpa using this
  have hwit : (witness a b k).language D = (witness a b k).denote (fun _ => none) :=
    Expr.language_of_closed _ (witness_freeVars a b k) _
  obtain ⟨Bl, hlen, hBl, hmem, hnd, -⟩ := exists_blocks a b k (bound r)
    (fun m hm => hab m hm m hm) k le_rfl (∅ : Finset D)
  obtain ⟨ν, hcomp, hν⟩ : Bl.flatten ∈ r.language D := by
    rw [hlang, hwit]
    exact hmem _
  obtain ⟨d', hd'⟩ := Infinite.exists_notMem_finset
    ((Bl.flatten.map Prod.snd).toFinset ∪ r.freeVars.biUnion fun y => (ν y).toFinset)
  have hfr : ∀ p ∈ [] ++ Bl.flatten ++ [], p.2 ≠ d' := fun p hp h =>
    hd' (Finset.mem_union_left _ (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨p, by simpa using hp, h⟩)))
  have hνd' : ∀ y ∈ r.freeVars, ν y ≠ some d' := fun y hy h =>
    hd' (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy, by simp [h]⟩))
  obtain ⟨w, hw, j, hj, hbj, haj⟩ := (claim D a b k hr : EClaim D a b k k r) ν (bound r) d' []
    Bl [] le_rfl le_rfl hlen.ge hBl (by simpa using hν) hνd' hfr (by simpa using hnd)
  have hw' : w ∈ (witness a b k).denote (fun _ => none) := by
    rw [← hwit, ← hlang]
    exact ⟨ν, hcomp, hw⟩
  obtain ⟨l, hl, h₁, h₂⟩ := witness_letters a b k _ w hw' _ hbj
  rcases h₁ with h₁ | h₁
  · exact hab l hl j hj h₁.symm
  · obtain rfl := hbb j hj l hl h₁
    exact haj (h₂ h₁)

-- `[Finite α]` and `[Countable D]` are not used: see `witness_language_separation_of_infinite`.
/-- **Strict language separation for iterated bindings.** Let `α` be a finite alphabet, `D` a
countably infinite set of data values and `k` a natural number, and let $i = k + 1$. Let `a` and `b`
be sequences of letters whose first `i` values $a\,0, \dots, a\,k, b\,0, \dots, b\,k$ are pairwise
distinct. Then no expression of level Eᵢ denotes the same data language as the witness rᵢ
($\mathrm{witness}\ a\ b\ k$), even allowing arbitrary additional variable names and compatible
initial valuations. Only the first `i` values of each sequence are used or required to be
distinct. -/
@[nolint unusedArguments]
public theorem witness_language_separation {α D : Type*} [Finite α] [Countable D]
    [Infinite D] (a b : ℕ → α) (k : ℕ)
    (hdistinct : Function.Injective (fun p : Bool × Fin (k + 1) =>
      if p.1 then a p.2.val else b p.2.val)) :
    ¬ ∃ r : Expr α, InLevel (.e k) r ∧ r.language D = (witness a b k).language D :=
  witness_language_separation_of_infinite a b k hdistinct

end Cslib.Databases.REWB
