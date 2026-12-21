/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.SetTheory.Determinacy.GaleStewart
public import MathlibExt.SetTheory.Cardinal.LargeCardinal.Measurable
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import MathlibExt.SetTheory.MeasurableNormalMeasure
import Mathlib.Order.PiLex
import Mathlib.Logic.Equiv.List
import Mathlib.Data.Finset.Sort

/-!
# Analytic determinacy from a measurable cardinal

Player II wins immediately for an empty payoff. For a nonempty analytic payoff, write it as
the range of a continuous map `f` on Baire space.

In the auxiliary game each move pairs a number with a label from the initial ordinal of the
measurable cardinal. Only player II's labels count towards the payoff. The label at each odd
turn is assigned to a finite approximation to a preimage of the numerical play. Labels must
respect strict lexicographic comparisons, with proper extensions **below** their prefixes.
A violation wins for player I and is witnessed in finite time, so Gale–Stewart applies.

Along a play in the range, the prefixes of a preimage would need strictly decreasing labels.
Thus a winning strategy for II projects to a winning strategy in the original game. Outside the
range the approximations are well-ordered. Given a winning strategy for I, use a normal measure
to find a set of labels such that, at each numerical history, every order embedding of its
approximations into that set yields the same numerical reply. Player I can use that reply
without seeing the labels: any purported loss could be lifted to a loss in the auxiliary game
by embedding the entire well-order into that set.
-/

noncomputable section

open Filter Set MeasureTheory
open MathlibExt.SetTheory.Determinacy

namespace MathlibExt.SetTheory.DeterminacyWanted

universe u

private abbrev Key := Lex (ℕ → WithTop ℕ)

private def pad (l : List ℕ) : Key := toLex fun i => (l[i]? : WithTop ℕ)

private lemma pad_end {l : List ℕ} {i : ℕ} (h : l.length ≤ i) : pad l i = ⊤ := by
  change l[i]? = none
  exact List.getElem?_eq_none h

private lemma pad_history {y : ℕ → ℕ} {n i : ℕ} (h : i < n) :
    pad (history y n) i = ↑(y i) := getElem?_history h

variable (f : (ℕ → ℕ) → ℕ → ℕ)

/-- At turn `i` use the decoded prefix only if it is short enough and compatible with the
numerical history. Otherwise repeat the root. Each prefix has a designated odd turn. -/
private def keyAt (x : ℕ → ℕ) (i : ℕ) (l : List ℕ) : Key := by
  classical
  exact if l.length ≤ i ∧ ∃ y, history y l.length = l ∧ history (f y) l.length = history x l.length
    then pad l else pad []

private def key (x : ℕ → ℕ) (i : ℕ) : Key :=
  keyAt f x i (Denumerable.ofNat (List ℕ) (i / 2))

private lemma key_congr {x z : ℕ → ℕ} {i : ℕ} (h : history x i = history z i) :
    key f x i = key f z i := by
  unfold key keyAt
  by_cases hl : (Denumerable.ofNat (List ℕ) (i / 2)).length ≤ i
  · rw [history_eq_of_le hl h]
  · simp only [hl, false_and, ↓reduceIte]

private lemma key_prefix (y : ℕ → ℕ) (n : ℕ) :
    key f (f y) (2 * Encodable.encode (history y n) + 1) = pad (history y n) := by
  have h := Encodable.length_le_encode (history y n)
  unfold key
  rw [show (2 * Encodable.encode (history y n) + 1) / 2 = Encodable.encode (history y n)
    by omega, Denumerable.ofNat_encode]
  exact ite_eq_left ⟨by omega, y, by rw [length_history], rfl⟩

private lemma key_cases {x : ℕ → ℕ} {a : Key} (ha : a ∈ range (key f x)) :
    ∃ y n, a = pad (history y n) ∧ history (f y) n = history x n := by
  obtain ⟨i, rfl⟩ := ha
  unfold key keyAt
  split
  · next h =>
      obtain ⟨_, y, hy, he⟩ := h
      exact ⟨y, _, congrArg pad hy.symm, he⟩
  · exact ⟨0, 0, by simp [history]⟩

/-- On a strictly descending sequence of padded prefixes, the first `i` coordinates eventually
stabilize. The next coordinate then decreases weakly, so it too stabilizes, necessarily below
the padding symbol. -/
private lemma stabilize {x : ℕ → ℕ} (q : ℕ → Key) (hq : ∀ m, q m ∈ range (key f x))
    (hd : StrictAnti q) (i : ℕ) : ∃ a : ℕ, ∀ᶠ m in atTop, q m i = ↑a := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    choose b hb using ih
    have hp : ∀ᶠ m in atTop, ∀ j : Fin i, q m j = ↑(b j j.isLt) :=
      eventually_all.mpr fun j => hb j j.isLt
    obtain ⟨N, hN⟩ := eventually_atTop.1 hp
    obtain ⟨v, ⟨m, hm, he⟩, hmin⟩ := wellFounded_lt.has_min
      ((fun r => q r i) '' Ici N) ⟨_, N, mem_Ici.mpr le_rfl, rfl⟩
    change N ≤ m at hm
    subst v
    have heq (n : ℕ) (hn : m < n) : q n i = q m i := by
      have hpre (j : ℕ) (hj : j < i) : q n j = q m j :=
        (hN n (hm.trans hn.le) ⟨j, hj⟩).trans (hN m hm ⟨j, hj⟩).symm
      obtain ⟨j, hj, hlt⟩ := hd hn
      rcases lt_trichotomy j i with h | rfl | h
      · exact (hlt.ne (hpre j h)).elim
      · exact (hmin _ ⟨n, hm.trans hn.le, rfl⟩ hlt).elim
      · exact hj i h
    have hfinite : q m i ≠ ⊤ := by
      intro ht
      have htail (n : ℕ) (hn : m < n) (j : ℕ) (hj : i ≤ j) : q n j = ⊤ := by
        obtain ⟨y, k, hk, _⟩ := key_cases f (hq n)
        have hi := (heq n hn).trans ht
        rw [hk] at hi ⊢
        by_cases hik : i < k
        · rw [pad_history hik] at hi
          exact (WithTop.coe_ne_top hi).elim
        · exact pad_end (by rw [length_history]; omega)
      obtain ⟨j, _, hlt⟩ := hd (show m + 1 < m + 2 by omega)
      by_cases hj : j < i
      · exact hlt.ne ((hN _ (by omega : N ≤ m + 2) ⟨j, hj⟩).trans
          (hN _ (by omega : N ≤ m + 1) ⟨j, hj⟩).symm)
      · exact hlt.ne ((htail _ (by omega : m < m + 2) j (by omega)).trans
          (htail _ (by omega : m < m + 1) j (by omega)).symm)
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hfinite
    exact ⟨a, (eventually_gt_atTop m).mono fun n hn => (heq n hn).trans ha.symm⟩

private lemma keys_wellFounded (hf : Continuous f) {x : ℕ → ℕ} (hx : x ∉ range f) :
    WellFoundedLT (range (key f x)) := by
  change WellFounded ((· < ·) : range (key f x) → _ → Prop)
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨?_⟩
  rintro ⟨q, hq⟩
  choose y hy using stabilize f (fun m => (q m).val) (fun m => (q m).property)
    (strictAnti_nat_of_succ_lt hq)
  apply hx
  refine ⟨y, ?_⟩
  funext i
  obtain ⟨_, ⟨z, N, rfl⟩, hyz, hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (E := fun _ => ℕ)).exists_subset_of_mem_open
      (show y ∈ f ⁻¹' PiNat.cylinder (f y) (i + 1) from PiNat.mem_cylinder_iff.mpr fun _ _ => rfl)
      ((PiNat.isOpen_cylinder _ _ _).preimage hf)
  obtain ⟨m, hm⟩ := (eventually_all.mpr (fun j : Fin (max N i + 1) => hy j)).exists
  obtain ⟨w, k, hk, hw⟩ := key_cases f (q m).property
  have hlarge : max N i < k := by
    by_contra! h
    have hj := hm ⟨max N i, by omega⟩
    rw [hk, pad_end (by rw [length_history]; exact h)] at hj
    exact WithTop.coe_ne_top hj.symm
  have hwz : w ∈ PiNat.cylinder z N := by
    refine PiNat.mem_cylinder_iff.mpr fun j hj => ?_
    have he := hm ⟨j, by omega⟩
    rw [hk, pad_history (by dsimp; omega)] at he
    exact (WithTop.coe_injective he).trans (PiNat.mem_cylinder_iff.mp hyz j hj)
  exact (PiNat.mem_cylinder_iff.mp (hsub hwz) i (by omega)).symm.trans
    (history_eq_history_iff.mp hw i (by omega))

/-! ### Homogeneous sets of labels -/

variable {α : Type u} [LinearOrder α] {U : Ultrafilter α} [CountableInterFilter (U : Filter α)]

/-- Normality rules out exceptional later labels for first labels of the chosen colour. -/
private lemma homogeneous_fin (hU : U.IsNormal) (n : ℕ) (c : (Fin n → α) → ℕ) :
    ∃ H ∈ U, ∃ k, ∀ t : Fin n → α, StrictMono t → (∀ i, t i ∈ H) → c t = k := by
  classical
  induction n with
  | zero =>
    refine ⟨univ, univ_mem, c Fin.elim0, fun t _ _ => congrArg c ?_⟩
    exact Subsingleton.elim _ _
  | succ n ih =>
    choose A hA k hk using fun a : α => ih (fun t => c (Fin.cons a t))
    have hc : ∃ r, ∀ᶠ a in U, k a = r := by
      by_contra! hr
      have hne : ∀ᶠ a in U, ∀ r, k a ≠ r :=
        eventually_countable_forall.mpr hr
      obtain ⟨a, ha⟩ := hne.exists
      exact ha _ rfl
    obtain ⟨r, hr⟩ := hc
    -- If many later labels were exceptional, normality would give a single first label
    -- for which a measure-one set of later labels missed its homogeneous set.
    have hgood : ∀ᶠ b in U, ∀ a < b, k a = r → b ∈ A a := by
      by_contra h
      have hbad := Ultrafilter.eventually_not.mpr h
      push Not at hbad
      let g (b : α) := if h : ∃ a < b, k a = r ∧ b ∉ A a then h.choose else b
      have hg : ∀ᶠ b in U, g b < b ∧ b ∉ A (g b) := by
        filter_upwards [hbad] with b hb
        simp only [g, dite_eq_left hb]
        exact ⟨hb.choose_spec.1, hb.choose_spec.2.2⟩
      obtain ⟨a, ha⟩ := hU g (hg.mono fun _ hb => hb.1)
      obtain ⟨b, hb, he, hm⟩ := (hg.and ((show ∀ᶠ b in U, g b = a from ha).and
        (show ∀ᶠ b in U, b ∈ A a from hA a))).exists
      exact hb.2 (he.symm ▸ hm)
    refine ⟨{b | k b = r ∧ ∀ a < b, k a = r → b ∈ A a}, hr.and hgood, r, ?_⟩
    intro t ht hmem
    have he := hk (t 0) (Fin.tail t) (fun _ _ h => ht (Fin.succ_lt_succ_iff.mpr h))
      (fun i => (hmem i.succ).2 _ (ht i.succ_pos) (hmem 0).1)
    rw [Fin.cons_self_tail] at he
    exact he.trans (hmem 0).1

private lemma homogeneous (hU : U.IsNormal) {β : Type} [LinearOrder β] [Finite β]
    (c : (β → α) → ℕ) :
    ∃ H ∈ U, ∃ k, ∀ t : β → α, StrictMono t → (∀ i, t i ∈ H) → c t = k := by
  let := Fintype.ofFinite β
  let e := Fintype.orderIsoFinOfCardEq β rfl
  obtain ⟨H, hH, k, hk⟩ := homogeneous_fin hU _ (fun s => c (s ∘ e.symm))
  refine ⟨H, hH, k, fun t ht hm => ?_⟩
  simpa [Function.comp_def] using hk (t ∘ e) (ht.comp e.strictMono) (fun i => hm (e i))

/-- A measure-one set is uncountable, so comparison of well-orders embeds each countable
well-order into it. -/
private lemma embed_labels [WellFoundedLT α] (hfree : (U : Filter α) ≤ cofinite)
    {H : Set α} (hH : H ∈ U) (β : Type) [LinearOrder β] [WellFoundedLT β] [Countable β] :
    Nonempty (β ↪o H) := by
  cases InitialSeg.total ((· < ·) : β → β → Prop) ((· < ·) : H → H → Prop) with
  | inl e => exact ⟨e.toRelEmbedding.orderEmbeddingOfLTEmbedding⟩
  | inr e =>
    have : Countable H := e.injective.countable
    have hne : ∀ᶠ a in U, ∀ b : H, a ≠ b.val :=
      eventually_countable_forall.mpr fun b => hfree (eventually_cofinite_ne b.val)
    obtain ⟨a, ha, hm⟩ := (hne.and (show ∀ᶠ a in U, a ∈ H from hH)).exists
    exact (ha ⟨a, hm⟩ rfl).elim

/-! ### The open game -/

/-- Player I wins as soon as two of II's labels fail to respect a strict comparison. -/
private def violation (α : Type u) [LinearOrder α] : Set (ℕ → ℕ × α) :=
  {z | ∃ i j, i % 2 = 1 ∧ j % 2 = 1 ∧
    key f (Prod.fst ∘ z) i < key f (Prod.fst ∘ z) j ∧ ¬(z i).2 < (z j).2}

private lemma violation_open [TopologicalSpace (ℕ × α)] [DiscreteTopology (ℕ × α)] :
    IsOpen (violation f α) := by
  rw [isOpen_iff_forall_mem_open]
  rintro z ⟨i, j, hi, hj, hk, hl⟩
  refine ⟨PiNat.cylinder z (max i j + 1), ?_, PiNat.isOpen_cylinder _ _ _,
    PiNat.mem_cylinder_iff.mpr fun _ _ => rfl⟩
  intro w hw
  have he := PiNat.mem_cylinder_iff.mp hw
  have he' (k : ℕ) (h : k ≤ max i j) : key f (Prod.fst ∘ w) k = key f (Prod.fst ∘ z) k :=
    key_congr f (history_eq_history_iff.mpr fun r hr => congrArg Prod.fst (he r (by omega)))
  refine ⟨i, j, hi, hj, ?_, ?_⟩
  · rwa [he' i (le_max_left ..), he' j (le_max_right ..)]
  · rwa [he i (by omega), he j (by omega)]

private lemma not_in_range [WellFoundedLT α] {z : ℕ → ℕ × α} (hz : z ∉ violation f α) :
    Prod.fst ∘ z ∉ range f := by
  rintro ⟨y, hy⟩
  let turn (n : ℕ) := 2 * Encodable.encode (history y n) + 1
  have hkey (n : ℕ) : key f (Prod.fst ∘ z) (turn n) = pad (history y n) := by
    rw [← hy]
    exact key_prefix f y n
  refine (wellFounded_iff_isEmpty_descending_chain.mp
    (wellFounded_lt : WellFounded ((· < ·) : α → α → Prop))).false
      ⟨fun n => (z (turn n)).2, fun n => ?_⟩
  by_contra hn
  apply hz
  refine ⟨turn (n + 1), turn n, by unfold turn; omega, by unfold turn; omega, ?_, hn⟩
  rw [hkey, hkey]
  refine ⟨n, fun j hj => (pad_history (y := y) (show j < n + 1 by omega)).trans
    (pad_history hj).symm, ?_⟩
  change pad (history y (n + 1)) n < pad (history y n) n
  rw [pad_history (by omega), pad_end (by rw [length_history])]
  exact WithTop.coe_lt_top _

/-! ### Replaying a strategy against a prescribed sequence -/

private def extend (p : List ℕ) (i : ℕ) := p.getD i 0

private lemma extend_history (x : ℕ → ℕ) (n : ℕ) :
    history (extend (history x n)) n = history x n := by
  refine history_eq_history_iff.mpr fun i hi => ?_
  rw [extend, List.getD_eq_getElem?_getD, getElem?_history hi]
  rfl

private def script (x : ℕ → ℕ) (g : ℕ → α) (p : List (ℕ × α)) : ℕ × α :=
  (x p.length, g p.length)

private lemma replay_congr {A : Type*} {σ τ σ' τ' : List A → A} {n : ℕ}
    (hσ : ∀ p, p.length < n → σ p = σ' p) (hτ : ∀ p, p.length < n → τ p = τ' p) :
    history (play σ τ) n = history (play σ' τ') n := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    have he := ih (fun p h => hσ p (by omega)) (fun p h => hτ p (by omega))
    rw [history_succ, history_succ, play_eq σ τ n, play_eq σ' τ' n, he]
    split
    · rw [hσ _ (by rw [length_history]; omega)]
    · rw [hτ _ (by rw [length_history]; omega)]

private lemma project_II [WellFoundedLT α] (a : α) (h : IIWins (violation f α)) :
    IIWins (range f) := by
  obtain ⟨τ, hτ⟩ := h
  let g := fun _ : ℕ => a
  let s (p : List ℕ) := (τ (history (play (script (extend p) g) τ) p.length)).1
  refine ⟨s, fun x hx => ?_⟩
  let z := play (script x g) τ
  have he : Prod.fst ∘ z = x := by
    funext n
    change (z n).1 = x n
    unfold z
    by_cases hn : n % 2 = 0
    · rw [followsI_play _ _ n hn, script, length_history]
    · have hn' : n % 2 = 1 := by omega
      rw [followsII_play _ _ n hn', hx n hn']
      unfold s
      rw [length_history]
      have hr : history z n = history (play (script (extend (history x n)) g) τ) n := by
        refine replay_congr (fun p hp => ?_) (fun _ _ => rfl)
        unfold script
        rw [history_eq_history_iff.mp (extend_history x n) _ hp]
      unfold z at hr
      rw [hr]
  exact he ▸ not_in_range f (hτ z (followsII_play _ _))

/-- For one numerical history, colour strictly increasing labellings of its finite ordered
set of keys by the numerical reply. Only those keys can affect the reply, even when the same
key has occurred several times. -/
private lemma uniform_reply (hU : U.IsNormal) (a : α) (σ : List (ℕ × α) → ℕ × α) (p : List ℕ) :
    ∃ H ∈ U, ∃ k, ∀ x : ℕ → ℕ, history x p.length = p →
      ∀ t : range (key f x) → α, StrictMono t → (∀ i, t i ∈ H) →
      (σ (history (play σ (script x (t ∘ rangeFactorization (key f x)))) p.length)).1 = k := by
  let b (i : Fin p.length) := key f (extend p) i
  have : Finite (range b) := (finite_range b).to_subtype
  let labels (s : range b → α) (i : ℕ) :=
    if hi : i < p.length then s (rangeFactorization b ⟨i, hi⟩) else a
  let c (s : range b → α) := (σ (history (play σ (script (extend p) (labels s))) p.length)).1
  obtain ⟨H, hH, k, hk⟩ := homogeneous hU c
  refine ⟨H, hH, k, ?_⟩
  intro x hx t ht hm
  have he : history (extend p) p.length = history x p.length := by
    conv_lhs => arg 1; rw [← hx]
    exact extend_history x _
  have hb (i : Fin p.length) : b i = key f x i := key_congr f (history_eq_of_le i.isLt.le he)
  have hsub : range b ⊆ range (key f x) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i, (hb i).symm⟩
  let s (i : range b) := t ⟨i, hsub i.property⟩
  have hs := hk s (fun _ _ h => ht h) (fun _ => hm _)
  have hr : history (play σ (script (extend p) (labels s))) p.length =
      history (play σ (script x (t ∘ rangeFactorization (key f x)))) p.length := by
    refine replay_congr (fun _ _ => rfl) (fun q hq => ?_)
    unfold script
    rw [history_eq_history_iff.mp he _ hq]
    congr 1
    simp only [labels, hq, ↓reduceDIte, s, Function.comp_apply]
    exact congrArg t (Subtype.ext (hb ⟨q.length, hq⟩))
  unfold c at hs
  rwa [hr] at hs

private lemma project_I [WellFoundedLT α] (hf : Continuous f) (hU : U.IsNormal)
    (hfree : (U : Filter α) ≤ cofinite) (a : α) (h : IWins (violation f α)) :
    IWins (range f) := by
  obtain ⟨σ, hσ⟩ := h
  choose H hH s hs using uniform_reply f hU a σ
  refine ⟨s, fun x hx => ?_⟩
  by_contra hbad
  have := keys_wellFounded f hf hbad
  have : Countable (range (key f x)) := (countable_range _).to_subtype
  -- All numerical histories together still require only countably many homogeneous sets.
  let D := {b | ∀ p, b ∈ H p}
  have hD : D ∈ U := eventually_countable_forall.mpr hH
  obtain ⟨e⟩ := embed_labels hfree hD (range (key f x))
  let t (i : range (key f x)) := (e i).val
  have ht : StrictMono t := fun _ _ h => e.strictMono h
  let g := t ∘ rangeFactorization (key f x)
  let z := play σ (script x g)
  have he : Prod.fst ∘ z = x := by
    funext n
    change (z n).1 = x n
    unfold z
    by_cases hn : n % 2 = 0
    · rw [followsI_play σ (script x g) n hn, hx n hn]
      have hr := hs (history x n) x (by rw [length_history]) t ht
        (fun i => (e i).property (history x n))
      rwa [length_history] at hr
    · rw [followsII_play σ (script x g) n (by omega), script, length_history]
  obtain ⟨i, j, hi, hj, hk, hl⟩ := hσ z (followsI_play _ _)
  rw [he] at hk
  apply hl
  unfold z
  rw [followsII_play σ (script x g) i hi, followsII_play σ (script x g) j hj,
    script, script, length_history, length_history]
  exact ht (show rangeFactorization (key f x) i < rangeFactorization (key f x) j from hk)

/-- **Martin's analytic determinacy theorem.** If there is a measurable cardinal, every analytic
subset of Baire space `ℕ^ℕ` is determined (D. A. Martin, *Measurable cardinals and analytic
games*, Fund. Math. 66 (1970) 287–291; Moschovakis, *Descriptive Set Theory*, 2nd ed., AMS 2009,
Theorem 6G.7, from the partition property that a measurable cardinal has by 6G.2 and 6G.5;
Woodin, *The continuum hypothesis, Part I*, Notices AMS 48 (2001)). The measurable cardinal may
live in any universe. -/
public theorem determined_of_analyticSet_of_isMeasurable {κ : Cardinal.{u}}
    (hκ : MetaMathlibExt.IsMeasurable κ) {S : Set (ℕ → ℕ)} (hS : AnalyticSet S) :
    Determined S := by
  obtain ⟨Y, _, _, g, hg, rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp hS
  cases isEmpty_or_nonempty Y with
  | inl h =>
    rw [range_eq_empty]
    exact Or.inr ⟨fun _ => 0, fun _ _ => notMem_empty _⟩
  | inr h =>
    obtain ⟨p, hp, hsurj⟩ := PolishSpace.exists_nat_nat_continuous_surjective Y
    let f := g ∘ p
    have hf : Continuous f := hg.comp hp
    rw [← hsurj.range_comp g]
    obtain ⟨U, hU, hfree, hcomplete⟩ :=
      MeasurableNormalMeasureWanted.isMeasurable_iff_exists_normal_measure.mp hκ
    have : CountableInterFilter (U : Filter κ.ord.ToType) :=
      CardinalInterFilter.toCountableInterFilter _ hκ.1
    have : Nonempty κ.ord.ToType := Filter.nonempty_of_neBot (U : Filter κ.ord.ToType)
    let a := Classical.arbitrary κ.ord.ToType
    let : TopologicalSpace (ℕ × κ.ord.ToType) := ⊥
    have : DiscreteTopology (ℕ × κ.ord.ToType) := ⟨rfl⟩
    exact (determined_of_isOpen (violation_open (α := κ.ord.ToType) f)).imp
      (project_I f hf hU hfree a) (project_II f a)

end MathlibExt.SetTheory.DeterminacyWanted
