/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import MathlibExt.Order.StrictTotalOrder
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Gale–Shapley stable marriage existence

Stable perfect matchings for two equal finite sides with strict total preferences.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Matching.GaleShapley

/-- **Strict preference order.** A strict total order on a type $\alpha$ is a binary relation
$<$ on $\alpha$ that is irreflexive ($a < a$ holds for no $a$), transitive ($a < b$ and $b < c$
imply $a < c$) and total on distinct elements ($a \ne b$ implies $a < b$ or $b < a$). In the
Gale–Shapley development it models strict preference. -/
abbrev StrictTotalOrder := MathlibExt.Order.StrictTotalOrder

namespace StrictTotalOrder

/-- **Building a strict total order from a relation.** A binary relation $<$ on a set $\alpha$
that is irreflexive ($a \not< a$ for all $a$), transitive ($a < b$ and $b < c$ imply $a < c$) and
total on distinct elements ($a \ne b$ implies $a < b$ or $b < a$) defines a strict total order on
$\alpha$ whose relation is $<$. -/
abbrev mk {α : Type*} (lt : α → α → Prop)
    (irrefl : ∀ a, ¬lt a a)
    (trans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (total : ∀ {a b}, a ≠ b → lt a b ∨ lt b a) :
    StrictTotalOrder α :=
  MathlibExt.Order.StrictTotalOrder.mk lt irrefl trans total

/-- **Relation of a strict total order.** The relation of a strict total order $T$ on a set
$\alpha$ is its underlying binary relation $<_T$ on $\alpha$, which is irreflexive, transitive,
and relates any two distinct elements in one direction or the other. -/
abbrev lt {α : Type*} (self : StrictTotalOrder α) : α → α → Prop :=
  MathlibExt.Order.StrictTotalOrder.lt self

/-- **Irreflexivity of a strict total order.** Let $T$ be a strict total order on a set $\alpha$,
with relation $<_T$. Then $a <_T a$ fails for every $a \in \alpha$. -/
abbrev irrefl {α : Type*} (self : StrictTotalOrder α) (a : α) : ¬self.lt a a :=
  MathlibExt.Order.StrictTotalOrder.irrefl self a

/-- **Transitivity of a strict total order.** Let $<$ be the relation of a strict total order on a
type $\alpha$. If $a, b, c \in \alpha$ satisfy $a < b$ and $b < c$, then $a < c$. -/
abbrev trans {α : Type*} (self : StrictTotalOrder α) {a b c : α}
    (h1 : self.lt a b) (h2 : self.lt b c) : self.lt a c :=
  MathlibExt.Order.StrictTotalOrder.trans self h1 h2

/-- **Strict total orders are total on distinct elements.** Let $<$ be the relation of a strict
total order on a type $\alpha$. If $a, b \in \alpha$ and $a \ne b$, then $a < b$ or $b < a$. -/
abbrev total {α : Type*} (self : StrictTotalOrder α) {a b : α} (h : a ≠ b) :
    self.lt a b ∨ self.lt b a :=
  MathlibExt.Order.StrictTotalOrder.total self h

/-- **Strict total orders are determined by their relation.** Let $T$ and $T'$ be strict total
orders on a set $\alpha$, with relations $<_T$ and $<_{T'}$. If $x <_T y \iff x <_{T'} y$ for all
$x, y \in \alpha$, then $T = T'$. -/
@[ext]
theorem ext {α : Type*} {T T' : StrictTotalOrder α} (h : T.lt = T'.lt) :
    T = T' :=
  MathlibExt.Order.StrictTotalOrder.ext h

/-- Compatibility instance for the former `GaleShapley` order instance.

For new code, use `MathlibExt.Order.StrictTotalOrder.isStrictTotalOrder` directly. -/
instance isStrictTotalOrder {α : Type*} (T : StrictTotalOrder α) :
    IsStrictTotalOrder α T.lt :=
  MathlibExt.Order.StrictTotalOrder.isStrictTotalOrder T

end StrictTotalOrder

/-- **Men's preferences.** For sets $M$ (men) and $W$ (women), a preference profile of the men
assigns to each $m \in M$ a strict total order on $W$, the preferences of $m$. -/
abbrev MPrefs (M W : Type*) := M → StrictTotalOrder W

/-- **Women's preference profile.** For types $M$ and $W$, a preference profile of $W$ over $M$
assigns to each $w \in W$ a strict total order on $M$, read as the strict preference of $w$
among the elements of $M$. -/
abbrev WPrefs (M W : Type*) := W → StrictTotalOrder M

/-- **Perfect matching.** A perfect matching between sets $M$ and $W$ is a bijection
$\mu \colon M \to W$, which matches each $m \in M$ with $\mu(m) \in W$. -/
abbrev PerfectMatching (M W : Type*) := M ≃ W

/-- **Blocking pair.** Let $M$ and $W$ be sets. Suppose that each $m \in M$ has a strict total
order $<_m$ of preference on $W$ and each $w \in W$ has a strict total order $<_w$ of preference
on $M$, where $x <_m y$ means that $m$ prefers $x$ to $y$, and likewise for $<_w$. For a perfect
matching $\mu$ between $M$ and $W$, a pair $(m, w) \in M \times W$ is a blocking pair when
$w <_m \mu(m)$ and $m <_w \mu^{-1}(w)$, that is, when $m$ prefers $w$ to $\mu(m)$ and $w$ prefers
$m$ to $\mu^{-1}(w)$. -/
def IsBlockingPair {M W : Type*}
    (mp : MPrefs M W) (wp : WPrefs M W) (μ : PerfectMatching M W) (m : M) (w : W) : Prop :=
  (mp m).lt w (μ m) ∧ (wp w).lt m (μ.symm w)

/-- **Stable perfect matching.** Let $M$ and $W$ be sets. Suppose that each $m \in M$ has a strict
total order of preference on $W$ and each $w \in W$ has a strict total order of preference on
$M$. A perfect matching $\mu$ between $M$ and $W$ is stable for these preferences when no pair
$(m, w) \in M \times W$ is a blocking pair for $\mu$. -/
def IsStable {M W : Type*} (mp : MPrefs M W) (wp : WPrefs M W) (μ : PerfectMatching M W) : Prop :=
  ∀ m w, ¬ IsBlockingPair mp wp μ m w

theorem isBlockingPair_iff {M W : Type*} (mp : MPrefs M W) (wp : WPrefs M W)
    (μ : PerfectMatching M W) (m : M) (w : W) :
    IsBlockingPair mp wp μ m w ↔ (mp m).lt w (μ m) ∧ (wp w).lt m (μ.symm w) :=
  Iff.rfl

theorem isStable_iff {M W : Type*} (mp : MPrefs M W) (wp : WPrefs M W)
    (μ : PerfectMatching M W) : IsStable mp wp μ ↔ ∀ m w, ¬ IsBlockingPair mp wp μ m w :=
  Iff.rfl


/-! ## Proof of Gale–Shapley via the men-proposing deferred-acceptance algorithm.

State: each man records the women he proposed to (`prop`); each woman holds her best
proposer so far (`hold`). A free man who has not proposed everywhere proposes to his
favourite remaining woman; she keeps the better of her old holder and the new proposer.
The number of proposals strictly grows each step and is bounded by `|M| * |W|`, so after
`K = |M| * |W| + 1` steps no man can propose; that state yields a stable matching. -/

/-- Deferred-acceptance state. -/
private structure DAState (M W : Type*) where
  prop : M → Finset W
  hold : W → Option M

/-- A man is free if no woman holds him. -/
private def DAState.Free {M W : Type*} (s : DAState M W) (m : M) : Prop :=
  ∀ w, s.hold w ≠ some m

/-- A man can propose if he is free and has not proposed to every woman. -/
private def DAState.CanPropose {M W : Type*} (s : DAState M W) (m : M) : Prop :=
  s.Free m ∧ ∃ w, w ∉ s.prop m

/-- No man can propose. -/
private def DAState.Done {M W : Type*} (s : DAState M W) : Prop :=
  ∀ m, ¬ s.CanPropose m

open scoped Classical in
/-- A woman picks between her old holder `o` and a new proposer `m`. -/
private noncomputable def womanChoice {M : Type*}
    (T : StrictTotalOrder M) (o : Option M) (m : M) : M :=
  match o with
  | none => m
  | some old => if T.lt old m then old else m

/-- The choice is one of the candidates and is at least as good as each of them. -/
private lemma womanChoice_spec {M : Type*}
    (T : StrictTotalOrder M) (o : Option M) (m : M) :
    let c := womanChoice T o m
    (c = m ∨ o = some c) ∧ (m = c ∨ T.lt c m) ∧
      ∀ old, o = some old → old = c ∨ T.lt c old := by
  cases o with
  | none => simp [womanChoice]
  | some old =>
    by_cases h : T.lt old m
    · simp [womanChoice, h]
    · have hor : old = m ∨ T.lt m old :=
        or_iff_not_imp_left.mpr fun hne => (T.total hne).resolve_left h
      simpa [womanChoice, h] using hor

/-- One proposal step: free man `m0` proposes to `w0`, who keeps the better candidate. -/
private noncomputable def dostep {M W : Type*} [DecidableEq M] [DecidableEq W]
    (wp : WPrefs M W) (s : DAState M W) (m0 : M) (w0 : W) : DAState M W :=
  { prop := fun m' => if m' = m0 then insert w0 (s.prop m0) else s.prop m',
    hold := fun w' =>
      if w' = w0 then some (womanChoice (wp w0) (s.hold w0) m0) else s.hold w' }

/-- Algorithm invariants: holders exist for proposed-to women; holders were proposed to;
holders are best among proposers; holders are unique; proposals go in preference order. -/
private def DAInv {M W : Type*}
    (mp : MPrefs M W) (wp : WPrefs M W) (s : DAState M W) : Prop :=
  (∀ w m', w ∈ s.prop m' → ∃ m, s.hold w = some m) ∧
  (∀ w m, s.hold w = some m → w ∈ s.prop m) ∧
  (∀ w m, s.hold w = some m → ∀ m', w ∈ s.prop m' → m' = m ∨ (wp w).lt m m') ∧
  (∀ m w₁ w₂, s.hold w₁ = some m → s.hold w₂ = some m → w₁ = w₂) ∧
  (∀ m w w', w ∈ s.prop m → w' ∉ s.prop m → w ≠ w' → (mp m).lt w w')

/-- A proposal step preserves the invariants. -/
private lemma dostep_preserves {M W : Type*} [DecidableEq M] [DecidableEq W]
    (mp : MPrefs M W) (wp : WPrefs M W) (s : DAState M W) (m0 : M) (w0 : W)
    (hfree : s.Free m0)
    (hfav : ∀ y, y ∉ s.prop m0 → w0 ≠ y → (mp m0).lt w0 y)
    (hinv : DAInv mp wp s) : DAInv mp wp (dostep wp s m0 w0) := by
  obtain ⟨hcovered, hproposed, hbest, hunique, horder⟩ := hinv
  obtain ⟨hfrom, hnew, hold⟩ := womanChoice_spec (wp w0) (s.hold w0) m0
  -- Both a proposal and a holding after the step are either the new pair or an old pair.
  have proposed (w : W) (m : M) :
      w ∈ (dostep wp s m0 w0).prop m ↔ (w = w0 ∧ m = m0) ∨ w ∈ s.prop m := by
    by_cases h : m = m0 <;> simp [dostep, h]
  have chosen {m : M} (h : (dostep wp s m0 w0).hold w0 = some m) :
      womanChoice (wp w0) (s.hold w0) m0 = m := by simpa [dostep] using h
  have held {w : W} {m : M} (h : (dostep wp s m0 w0).hold w = some m) :
      (w = w0 ∧ m = m0) ∨ s.hold w = some m := by
    by_cases hw : w = w0
    · subst w
      obtain rfl := chosen h
      exact hfrom.imp_left fun he => ⟨rfl, he⟩
    · exact Or.inr (by simpa [dostep, hw] using h)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w m hp
    by_cases hw : w = w0
    · simp [dostep, hw]
    · simpa [dostep, hw] using hcovered w m (by simpa [proposed, hw] using hp)
  · intro w m hm
    exact (proposed w m).2 ((held hm).imp_right (hproposed w m))
  · intro w m hm m' hp
    by_cases hw : w = w0
    · subst w
      obtain rfl := chosen hm
      rcases (proposed w0 m').1 hp with ⟨_, rfl⟩ | hprev
      · exact hnew
      obtain ⟨old, ho⟩ := hcovered w0 m' hprev
      rcases hold old ho with rfl | hlt
      · exact hbest w0 _ ho m' hprev
      rcases hbest w0 old ho m' hprev with rfl | hlt'
      · exact Or.inr hlt
      · exact Or.inr ((wp w0).trans hlt hlt')
    · exact hbest w m (by simpa [dostep, hw] using hm) m' (by simpa [proposed, hw] using hp)
  · intro m w₁ w₂ h₁ h₂
    by_cases he : m = m0
    · subst m
      exact ((held h₁).resolve_right (hfree w₁)).1.trans
        ((held h₂).resolve_right (hfree w₂)).1.symm
    · exact hunique m w₁ w₂ ((held h₁).resolve_left fun h => he h.2)
        ((held h₂).resolve_left fun h => he h.2)
  · intro m w w' hw hw' hne
    have hnot : w' ∉ s.prop m := fun h => hw' ((proposed w' m).2 (Or.inr h))
    rcases (proposed w m).1 hw with ⟨rfl, rfl⟩ | hprev
    · exact hfav w' hnot hne
    · exact horder m w w' hprev hnot hne

/-- Total number of proposals made so far. -/
private def DAMeasure {M W : Type*} [Fintype M] (s : DAState M W) : ℕ :=
  ∑ m ∈ Finset.univ, (s.prop m).card

/-- Each proposal step adds exactly one proposal. -/
private lemma dostep_measure {M W : Type*} [Fintype M] [DecidableEq M] [DecidableEq W]
    (wp : WPrefs M W) (s : DAState M W) (m0 : M) (w0 : W)
    (hnew : w0 ∉ s.prop m0) :
    DAMeasure (dostep wp s m0 w0) = DAMeasure s + 1 := by
  unfold DAMeasure
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ m0),
    ← Finset.sum_erase_add _ (fun m => (s.prop m).card) (Finset.mem_univ m0), Nat.add_assoc]
  congr 1
  · refine Finset.sum_congr rfl fun m hm => ?_
    simp [dostep, Finset.ne_of_mem_erase hm]
  · simp [dostep, Finset.card_insert_of_notMem hnew]

/-- The measure is bounded by `|M| * |W|`. -/
private lemma DAMeasure_le {M W : Type*} [Fintype M] [Fintype W]
    (s : DAState M W) : DAMeasure s ≤ Fintype.card M * Fintype.card W := by
  unfold DAMeasure
  calc ∑ m ∈ Finset.univ, (s.prop m).card
      ≤ Finset.univ.card • Fintype.card W :=
        Finset.sum_le_card_nsmul _ _ _ (fun m _ => Finset.card_le_univ _)
    _ = Fintype.card M * Fintype.card W := by
        rw [Finset.card_univ, smul_eq_mul]

/-- One algorithm step: the chosen free man proposes to his favourite remaining woman. -/
private noncomputable def dastep {M W : Type*} [Finite W] [DecidableEq M] [DecidableEq W]
    (mp : MPrefs M W) (wp : WPrefs M W) (s : DAState M W)
    (h : ∃ m, s.CanPropose m) : DAState M W :=
  let wf := Finite.wellFounded_of_trans_of_irrefl (mp h.choose).lt
  dostep wp s h.choose (wf.min {w | w ∉ s.prop h.choose} h.choose_spec.2)

/-- Characterisation of the algorithm step. -/
private lemma dastep_spec {M W : Type*} [Finite W] [DecidableEq M] [DecidableEq W]
    (mp : MPrefs M W) (wp : WPrefs M W) (s : DAState M W)
    (h : ∃ m, s.CanPropose m) :
    ∃ m0 w0, s.Free m0 ∧ w0 ∉ s.prop m0 ∧
      (∀ y, y ∉ s.prop m0 → w0 ≠ y → (mp m0).lt w0 y) ∧
      dastep mp wp s h = dostep wp s m0 w0 := by
  let remaining : Set W := {w | w ∉ s.prop h.choose}
  have wf := Finite.wellFounded_of_trans_of_irrefl (mp h.choose).lt
  refine ⟨h.choose, wf.min remaining h.choose_spec.2, h.choose_spec.1,
    wf.min_mem remaining h.choose_spec.2, fun y hy hne => ?_, rfl⟩
  exact ((mp h.choose).total hne).resolve_right (wf.not_lt_min remaining (x := y) hy)

private lemma dastep_preserves {M W : Type*} [Finite W] [DecidableEq M] [DecidableEq W]
    (mp : MPrefs M W) (wp : WPrefs M W) (s : DAState M W)
    (h : ∃ m, s.CanPropose m) (hinv : DAInv mp wp s) :
    DAInv mp wp (dastep mp wp s h) := by
  obtain ⟨m0, w0, hfree, -, hfav, heq⟩ := dastep_spec mp wp s h
  rw [heq]
  exact dostep_preserves mp wp s m0 w0 hfree hfav hinv

private lemma dastep_measure {M W : Type*} [Fintype M] [Finite W] [DecidableEq M] [DecidableEq W]
    (mp : MPrefs M W) (wp : WPrefs M W) (s : DAState M W)
    (h : ∃ m, s.CanPropose m) :
    DAMeasure (dastep mp wp s h) = DAMeasure s + 1 := by
  obtain ⟨m0, w0, -, hnew, -, heq⟩ := dastep_spec mp wp s h
  rw [heq]
  exact dostep_measure wp s m0 w0 hnew

/-- Initial state: no proposals, no holders. -/
private def dainit {M W : Type*} : DAState M W :=
  { prop := fun _ => ∅, hold := fun _ => none }

private lemma dainit_inv {M W : Type*}
    (mp : MPrefs M W) (wp : WPrefs M W) : DAInv mp wp dainit := by
  simp [DAInv, dainit]

private lemma dainit_measure {M W : Type*} [Fintype M] :
    DAMeasure (dainit : DAState M W) = 0 := by
  simp [DAMeasure, dainit]

open scoped Classical in
/-- Run the algorithm for `n` steps (stopping early once done). -/
private noncomputable def darun {M W : Type*} [Finite W] [DecidableEq M] [DecidableEq W]
    (mp : MPrefs M W) (wp : WPrefs M W) : ℕ → DAState M W → DAState M W
  | 0, s => s
  | n + 1, s =>
    if h : ∃ m, s.CanPropose m then darun mp wp n (dastep mp wp s h) else s

private lemma darun_inv {M W : Type*} [Finite W] [DecidableEq M] [DecidableEq W]
    (mp : MPrefs M W) (wp : WPrefs M W) (n : ℕ) (s : DAState M W)
    (hinv : DAInv mp wp s) : DAInv mp wp (darun mp wp n s) := by
  induction n generalizing s with
  | zero => exact hinv
  | succ n ih =>
    rw [darun]
    split
    · next h => exact ih _ (dastep_preserves mp wp s h hinv)
    · exact hinv

private lemma darun_grows {M W : Type*} [Fintype M] [Finite W] [DecidableEq M] [DecidableEq W]
    (mp : MPrefs M W) (wp : WPrefs M W) (n : ℕ) (s : DAState M W) :
    (darun mp wp n s).Done ∨ DAMeasure (darun mp wp n s) ≥ DAMeasure s + n := by
  induction n generalizing s with
  | zero => exact Or.inr (by simp [darun])
  | succ n ih =>
    rw [darun]
    split
    · next h =>
      refine (ih (dastep mp wp s h)).imp_right fun hg => ?_
      rw [dastep_measure, Nat.add_right_comm] at hg
      exact hg
    · next h => exact Or.inl (fun m hm => h ⟨m, hm⟩)

/-- **Existence of stable perfect matchings.** Let $M$ and $W$ be finite sets with the same
number of elements. Suppose that each $m \in M$ has a strict total order of preference on $W$ and
each $w \in W$ has a strict total order of preference on $M$. Then some perfect matching between
$M$ and $W$ is stable for these preferences.

This is the Gale–Shapley theorem, stated without decidability assumptions on $M$ and $W$. -/
theorem gale_shapley_exists_stable_matching_general
    {M W : Type*} [Fintype M] [Fintype W]
    (hCard : Fintype.card M = Fintype.card W)
    (mp : MPrefs M W) (wp : WPrefs M W) :
    ∃ μ : PerfectMatching M W, IsStable mp wp μ := by
  classical
  -- Enumerate W without repetition to use well-founded minima for proposals.
  have : Finite W := by
    let l := (Finset.univ : Finset W).toList
    refine ⟨(Equiv.ofBijective l.get ⟨(Finset.nodup_toList _).injective_get, ?_⟩).symm⟩
    exact fun w => List.mem_iff_get.mp (by simp [l])
  let K := Fintype.card M * Fintype.card W + 1
  let s := darun mp wp K dainit
  have hdone : s.Done := by
    refine (darun_grows mp wp K dainit).resolve_right fun hg => ?_
    rw [dainit_measure, Nat.zero_add] at hg
    exact Nat.not_succ_le_self _ (hg.trans (DAMeasure_le s))
  obtain ⟨hcovered, hproposed, hbest, hunique, horder⟩ :=
    darun_inv mp wp K dainit (dainit_inv mp wp)
  -- A free man would have proposed everywhere, so every woman would hold a distinct
  -- man other than him. This would inject W into a proper subset of M.
  have hall (m : M) : ∃ w, s.hold w = some m := by
    by_contra h
    have hfree : s.Free m := fun w hw => h ⟨w, hw⟩
    have hfull (w : W) : w ∈ s.prop m := by
      by_contra hw
      exact hdone m ⟨hfree, w, hw⟩
    choose f hf using fun w => hcovered w m (hfull w)
    have hinj : Function.Injective f := by
      intro a b hab
      exact hunique (f b) a b (by rw [hf, hab]) (hf b)
    refine hCard.not_gt (Fintype.card_lt_of_injective_of_notMem f hinj (b := m) ?_)
    rintro ⟨w, rfl⟩
    exact hfree w (hf w)
  choose f hf using hall
  have hinj : Function.Injective f := by
    intro a b hab
    exact Option.some.inj ((hf a).symm.trans ((congrArg s.hold hab).trans (hf b)))
  have hsurj : Function.Surjective f := by
    by_contra h
    exact hCard.not_lt (Fintype.card_lt_of_injective_not_surjective f hinj h)
  let μ := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hμ (m : M) : s.hold (μ m) = some m := hf m
  refine ⟨μ, fun m w ⟨hm, hw⟩ => ?_⟩
  have hmem : w ∈ s.prop m := by
    by_contra h
    exact asymm hm (horder m (μ m) w (hproposed _ _ (hμ m)) h (ne_of_irrefl' hm))
  have hold : s.hold w = some (μ.symm w) := by
    simpa only [μ.apply_symm_apply] using hμ (μ.symm w)
  exact (hbest w _ hold m hmem).elim (ne_of_irrefl hw) (asymm hw)


set_option linter.unusedDecidableInType false in
/--
**Gale–Shapley theorem.** Let $M$ and $W$ be finite sets with the same number of elements.
Suppose that each $m \in M$ has a strict total order of preference on $W$ and each $w \in W$ has
a strict total order of preference on $M$. Then some perfect matching between $M$ and $W$ is
stable for these preferences.

Source: D. Gale and L. S. Shapley, "College Admissions and the Stability of Marriage", American
Mathematical Monthly 69 (1962), 9–15, DOI 10.2307/2312726.
It follows from `gale_shapley_exists_stable_matching_general`; the instances `[DecidableEq M]` and
`[DecidableEq W]` are unused and keep the source's shape.
Proves `Wanted` entry `gale_shapley_exists_stable_matching`.
-/
@[nolint unusedArguments]
theorem gale_shapley_exists_stable_matching
    {M W : Type*} [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hCard : Fintype.card M = Fintype.card W)
    (mp : MPrefs M W) (wp : WPrefs M W) :
    ∃ μ : PerfectMatching M W, IsStable mp wp μ :=
  gale_shapley_exists_stable_matching_general hCard mp wp

end MathlibExt.Combinatorics.Matching.GaleShapley
