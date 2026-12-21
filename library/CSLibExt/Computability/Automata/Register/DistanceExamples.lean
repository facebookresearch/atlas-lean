/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.RepeatedLetter

/-!
# Example 5: the `k`-th last letter equals the last letter

This module formalizes Example 5 of Section 3 of Klin, Lasota, and Toruńczyk (FoSSaCS 2021). Fix
`k ≥ 2`. The language `kthLastEqLast k` consists of the data words of length at least `k` whose
`k`-th last atom equals the last atom.

## Main definitions

* `kthLastRel R k`: words `u p v q` with `|v| + 2 = k` and `R p q` on atoms, so `p` is the `k`-th
  last letter and `q` the last one. Example 5 is `kthLastEqLast k = kthLastRel (· = ·) k`.
* `kthChainNRA g k`: the one-register automaton with `k + 1` states `0, …, k` drawn in the paper:
  state `0` loops, then stores an atom and moves to `1`, then counts up to `k - 1`, and the last
  transition, guarded by `g`, enters the accepting state `k`.
* `shortWordsNRA k`: a counter accepting exactly the words of length less than `k`.
* `kthLastDRA k`: the deterministic automaton with `k` registers described in the paper, where
  register `i` holds the atom at the latest position congruent to `i` modulo `k`. Besides the
  position modulo `k`, its control state records whether `k - 1` letters have been read and whether
  the current word is accepted, so it has `4k` states rather than the `k` mentioned in the paper.
* `RegisterAutomaton.sum`: the disjoint union of two register automata with the same number of
  registers, recognizing the union of their languages.

## Main results

* `kthChainNRA_language`: with the guard `x = x₁`, the chain recognizes `kthLastEqLast k`; with
  `x ≠ x₁` it recognizes `kthLastRel (· ≠ ·) k`. The construction works over every relational
  structure.
* `compl_kthLastEqLast`: the complement of Example 5 is `kthLastRel (· ≠ ·) k` together with the
  words of length less than `k`.
* `isOneNRARecognizable_kthLastEqLast`, `isOneNRARecognizable_compl_kthLastEqLast`: Example 5 and
  its complement are recognized by one-register nondeterministic automata.
* `kthLastDRA_language`, `kthLastDRA_isDeterministic`, `exists_kRegister_dra_kthLastEqLast`:
  over every relational structure, Example 5 is recognized by a deterministic automaton with `k`
  registers.
* `isDRARecognizable_kthLastEqLast`: over equality atoms, Example 5 and its complement are
  deterministically recognizable, as Theorem 1 predicts from the two nondeterministic automata.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Section 3 (Example 5).
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal

/-! ### Disjoint union of register automata -/

section Sum

variable {Sig : ℕ → Type*} {Atom S Q Q₁ Q₂ : Type*} {M : RelStructure Sig Atom} {r : ℕ}

/-- Rename the control states of a transition rule. -/
def TransitionRule.mapState (f : Q₁ → Q) (t : TransitionRule Q₁ S Sig r) :
    TransitionRule Q S Sig r :=
  ⟨f t.src, t.label, t.guard, t.store, f t.dst⟩

namespace RegisterAutomaton

/-- The disjoint union of two register automata with the same number of registers. -/
def sum (A : RegisterAutomaton M S Q₁ r) (B : RegisterAutomaton M S Q₂ r) :
    RegisterAutomaton M S (Q₁ ⊕ Q₂) r where
  init := Sum.inl '' A.init ∪ Sum.inr '' B.init
  accept := Sum.inl '' A.accept ∪ Sum.inr '' B.accept
  rules := TransitionRule.mapState Sum.inl '' A.rules ∪ TransitionRule.mapState Sum.inr '' B.rules
  rules_finite := (A.rules_finite.image _).union (B.rules_finite.image _)

variable (A : RegisterAutomaton M S Q₁ r) (B : RegisterAutomaton M S Q₂ r)

/-- Let `f : Q₁ → Q` be injective, and suppose that every rule of `C` whose source is `f q` for
some `q` is the `f`-renaming of a rule of `A`, and that the `f`-renaming of every rule of `A` is a
rule of `C`. Then the runs of `C` from `⟨f q, a⟩` are exactly the `f`-renamings of the runs of `A`
from `⟨q, a⟩`. -/
private theorem run_mapState_iff {C : RegisterAutomaton M S Q r} {f : Q₁ → Q}
    (hf : Function.Injective f)
    (hrules : ∀ t ∈ C.rules, ∀ q, t.src = f q → t ∈ TransitionRule.mapState f '' A.rules)
    (hmap : TransitionRule.mapState f '' A.rules ⊆ C.rules)
    {q : Q₁} {a : Fin r → Option Atom} {w : List (S × Atom)} {c' : Config Q Atom r} :
    C.Run ⟨f q, a⟩ w c' ↔ ∃ d, A.Run ⟨q, a⟩ w d ∧ c' = ⟨f d.state, d.regs⟩ := by
  induction w generalizing q a with
  | nil =>
    constructor
    · intro h
      cases h
      exact ⟨_, .nil _, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      cases hd
      exact .nil _
  | cons p w ih =>
    constructor
    · intro h
      cases h with
      | @cons _ c₁ _ _ _ hs hr =>
        obtain ⟨t, ht, hsrc, hlab, hdst, hg, hregs⟩ := hs
        obtain ⟨t', ht', rfl⟩ := hrules t ht q hsrc
        obtain ⟨st, regs⟩ := c₁
        change f t'.dst = st at hdst
        subst hdst
        obtain ⟨d, hd, rfl⟩ := ih.mp hr
        exact ⟨d, .cons ⟨t', ht', hf hsrc, hlab, rfl, hg, hregs⟩ hd, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      cases hd with
      | @cons _ c₁ _ _ _ hs hr =>
        obtain ⟨t, ht, hsrc, hlab, hdst, hg, hregs⟩ := hs
        exact .cons (c₁ := (⟨f c₁.state, c₁.regs⟩ : Config Q Atom r))
          ⟨t.mapState f, hmap ⟨t, ht, rfl⟩, congrArg f hsrc, hlab,
            congrArg f hdst, hg, hregs⟩ (ih.mpr ⟨_, hr, rfl⟩)

theorem sum_run_inl {q : Q₁} {a : Fin r → Option Atom} {w : List (S × Atom)}
    {c' : Config (Q₁ ⊕ Q₂) Atom r} :
    (A.sum B).Run ⟨.inl q, a⟩ w c' ↔ ∃ d, A.Run ⟨q, a⟩ w d ∧ c' = ⟨.inl d.state, d.regs⟩ := by
  refine run_mapState_iff A Sum.inl_injective ?_ Set.subset_union_left
  rintro t (ht | ⟨t', -, rfl⟩) q hsrc
  · exact ht
  · cases hsrc

theorem sum_run_inr {q : Q₂} {a : Fin r → Option Atom} {w : List (S × Atom)}
    {c' : Config (Q₁ ⊕ Q₂) Atom r} :
    (A.sum B).Run ⟨.inr q, a⟩ w c' ↔ ∃ d, B.Run ⟨q, a⟩ w d ∧ c' = ⟨.inr d.state, d.regs⟩ := by
  refine run_mapState_iff B Sum.inr_injective ?_ Set.subset_union_right
  rintro t (⟨t', -, rfl⟩ | ht) q hsrc
  · cases hsrc
  · exact ht

/-- The disjoint union recognizes the union of the two languages. -/
theorem language_sum : (A.sum B).language = A.language + B.language := by
  ext w
  rw [Language.mem_add]
  simp only [mem_language_iff]
  constructor
  · rintro ⟨q₀, hq₀, c, hr, hc⟩
    rcases hq₀ with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨d, hd, rfl⟩ := (sum_run_inl A B).mp hr
      refine Or.inl ⟨q, hq, d, hd, ?_⟩
      rcases hc with ⟨_, h, he⟩ | ⟨_, -, he⟩
      · exact Sum.inl.inj he ▸ h
      · cases he
    · obtain ⟨d, hd, rfl⟩ := (sum_run_inr A B).mp hr
      refine Or.inr ⟨q, hq, d, hd, ?_⟩
      rcases hc with ⟨_, -, he⟩ | ⟨_, h, he⟩
      · cases he
      · exact Sum.inr.inj he ▸ h
  · rintro (⟨q, hq, d, hd, hacc⟩ | ⟨q, hq, d, hd, hacc⟩)
    · exact ⟨.inl q, Or.inl ⟨q, hq, rfl⟩, _, (sum_run_inl A B).mpr ⟨d, hd, rfl⟩,
        Or.inl ⟨_, hacc, rfl⟩⟩
    · exact ⟨.inr q, Or.inr ⟨q, hq, rfl⟩, _, (sum_run_inr A B).mpr ⟨d, hd, rfl⟩,
        Or.inr ⟨_, hacc, rfl⟩⟩

end RegisterAutomaton

end Sum

/-! ### The languages -/

section Languages

variable {S Atom : Type*}

/-- Words `u p v q` with `|v| + 2 = k` whose `k`-th last atom `p` and last atom `q` satisfy
`R p q`. -/
def kthLastRel (R : Atom → Atom → Prop) (k : ℕ) : Language (S × Atom) :=
  {w | ∃ u p v q, w = u ++ p :: (v ++ [q]) ∧ v.length + 2 = k ∧ R p.2 q.2}

/-- **Example 5**: for `k ≥ 2`, the words of length at least `k` whose `k`-th last atom equals the
last atom (`kthLastRel (· = ·) k`, which is empty for `k ≤ 1`). -/
def kthLastEqLast (k : ℕ) : Language (S × Atom) :=
  kthLastRel (· = ·) k

/-- The words of length less than `k`. -/
def shortWords (k : ℕ) : Language (S × Atom) :=
  {w | w.length < k}

theorem mem_shortWords {k : ℕ} {w : List (S × Atom)} :
    w ∈ (shortWords k : Language (S × Atom)) ↔ w.length < k :=
  Iff.rfl

theorem mem_kthLastRel {R : Atom → Atom → Prop} {k : ℕ} {w : List (S × Atom)} :
    w ∈ (kthLastRel R k : Language (S × Atom)) ↔
      ∃ u p v q, w = u ++ p :: (v ++ [q]) ∧ v.length + 2 = k ∧ R p.2 q.2 :=
  Iff.rfl

/-- In terms of positions: for `k ≥ 2`, a word lies in `kthLastRel R k` iff it has length at least
`k` and its atoms at positions `|w| - k` and `|w| - 1` are related by `R`. -/
theorem mem_kthLastRel_iff_getElem {R : Atom → Atom → Prop} {k : ℕ} (hk : 2 ≤ k)
    {w : List (S × Atom)} :
    w ∈ (kthLastRel R k : Language (S × Atom)) ↔
      ∃ h : k ≤ w.length, R (w[w.length - k]'(by omega)).2 (w[w.length - 1]'(by omega)).2 := by
  constructor
  · rintro ⟨u, p, v, q, rfl, hv, hR⟩
    have hlen : (u ++ p :: (v ++ [q])).length = u.length + v.length + 2 := by simp; omega
    refine ⟨by omega, ?_⟩
    have h1 : (u ++ p :: (v ++ [q]))[(u ++ p :: (v ++ [q])).length - k]'(by omega) = p := by
      simp only [hlen]
      rw [List.getElem_append_right (by omega)]
      simp [show u.length + v.length + 2 - k - u.length = 0 by omega]
    have h2 : (u ++ p :: (v ++ [q]))[(u ++ p :: (v ++ [q])).length - 1]'(by omega) = q := by
      rw [List.getElem_length_sub_one_eq_getLast (by simp), List.getLast_append_of_ne_nil _
        (by simp)]
      simp
    rw [h1, h2]
    exact hR
  · rintro ⟨hlen, hR⟩
    set n := w.length - k with hn
    have hdrop : (w.drop n).length = k := by simp; omega
    obtain ⟨p, rest, hrest⟩ : ∃ p rest, w.drop n = p :: rest := by
      cases h : w.drop n with
      | nil => rw [h] at hdrop; simp at hdrop; omega
      | cons p rest => exact ⟨p, rest, rfl⟩
    have hrest_len : rest.length = k - 1 := by rw [hrest] at hdrop; simp at hdrop; omega
    have hne : rest ≠ [] := by
      intro h
      rw [h] at hrest_len
      simp at hrest_len
      omega
    have hw : w = w.take n ++ p :: (rest.dropLast ++ [rest.getLast hne]) := by
      rw [List.dropLast_append_getLast hne, ← hrest, List.take_append_drop]
    refine ⟨w.take n, p, rest.dropLast, rest.getLast hne, hw, ?_, ?_⟩
    · simp [List.length_dropLast]
      omega
    · have hp : w[w.length - k]'(by omega) = p := by
        have : w[n]'(by omega) = (w.drop n)[0]'(by omega) := by simp
        rw [this]
        simp [hrest]
      have hq : w[w.length - 1]'(by omega) = rest.getLast hne := by
        rw [List.getElem_length_sub_one_eq_getLast (by omega), List.getLast_congr _ (by simp) hw,
          List.getLast_append_of_ne_nil _ (by simp)]
        simp
      rw [← hp, ← hq]
      exact hR

/-- The decomposition `u p v q` with `|v| + 2 = k` is unique. -/
theorem kthLast_decomp_unique {u u' v v' : List (S × Atom)} {p p' q q' : S × Atom}
    (h : u ++ p :: (v ++ [q]) = u' ++ p' :: (v' ++ [q'])) (hv : v.length = v'.length) :
    u = u' ∧ p = p' ∧ v = v' ∧ q = q' := by
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  obtain ⟨rfl, h₂⟩ := List.append_inj h (by omega)
  obtain ⟨rfl, h₃⟩ := List.cons.inj h₂
  obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp h₃
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- For `k ≥ 2`, the complement of Example 5 consists of the words of length less than `k` together
with the words of length at least `k` whose `k`-th last atom differs from the last atom. -/
theorem compl_kthLastEqLast {k : ℕ} (hk : 2 ≤ k) :
    (kthLastEqLast k : Language (S × Atom))ᶜ =
      kthLastRel (· ≠ ·) k + shortWords k := by
  ext w
  rw [Language.mem_add]
  change w ∉ kthLastEqLast k ↔ w ∈ kthLastRel (· ≠ ·) k ∨ w.length < k
  constructor
  · intro hw
    by_cases hlen : w.length < k
    · exact Or.inr hlen
    · left
      have hmem : w ∈ (kthLastRel (fun _ _ => True) k : Language (S × Atom)) :=
        (mem_kthLastRel_iff_getElem hk).mpr ⟨by omega, trivial⟩
      obtain ⟨u, p, v, q, rfl, hv, -⟩ := hmem
      exact ⟨u, p, v, q, rfl, hv, fun h => hw ⟨u, p, v, q, rfl, hv, h⟩⟩
  · rintro (⟨u, p, v, q, rfl, hv, hne⟩ | hlen) ⟨u', p', v', q', h, hv', heq⟩
    · obtain ⟨-, rfl, -, rfl⟩ := kthLast_decomp_unique h.symm (by omega)
      exact hne heq
    · rw [h] at hlen
      simp at hlen
      omega

end Languages

/-! ### The chain automaton -/

section Chain

variable {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom) (S : Type*) [Finite S]

/-- The transition rules of the chain automaton with final guard `g`. -/
def KthChainRule (g : QFFormula Sig 1) (k : ℕ) (t : TransitionRule (Fin (k + 1)) S Sig 1) :
    Prop :=
  (t.src.val = 0 ∧ t.guard = .top ∧ t.store = none ∧ t.dst.val = 0) ∨
    (t.src.val = 0 ∧ t.guard = .top ∧ t.store = some 0 ∧ t.dst.val = 1) ∨
    (1 ≤ t.src.val ∧ t.src.val + 2 ≤ k ∧ t.guard = .top ∧ t.store = none ∧
      t.dst.val = t.src.val + 1) ∨
    (t.src.val + 1 = k ∧ t.guard = g ∧ t.store = none ∧ t.dst.val = k)

/-- **Example 5**: the one-register automaton with states `0, …, k` drawn in the paper, with final
guard `g` (`x = x₁` for the language, `x ≠ x₁` for the long words of its complement). -/
def kthChainNRA (g : QFFormula Sig 1) (k : ℕ) : RegisterAutomaton M S (Fin (k + 1)) 1 where
  init := {0}
  accept := {q | q.val = k}
  rules := {t | KthChainRule S g k t}
  rules_finite := by
    refine (Set.finite_range fun x : Fin (k + 1) × S × Bool × Option (Fin 1) × Fin (k + 1) =>
      (⟨x.1, x.2.1, if x.2.2.1 then .top else g, x.2.2.2.1, x.2.2.2.2⟩ :
        TransitionRule (Fin (k + 1)) S Sig 1)).subset ?_
    intro t ht
    have hg : t.guard = .top ∨ t.guard = g := by
      rcases ht with h | h | h | h
      · exact Or.inl h.2.1
      · exact Or.inl h.2.1
      · exact Or.inl h.2.2.1
      · exact Or.inr h.2.1
    rcases hg with hg | hg
    · refine ⟨(t.src, t.label, true, t.store, t.dst), ?_⟩
      cases t
      simp_all
    · refine ⟨(t.src, t.label, false, t.store, t.dst), ?_⟩
      cases t
      simp_all

variable {M S}

/-- No transition leaves the accepting state `k`. -/
theorem kthChainNRA_run_of_final {g : QFFormula Sig 1} {k : ℕ} (hk : 1 ≤ k)
    {c c' : Config (Fin (k + 1)) Atom 1} {w : List (S × Atom)} (hc : c.state.val = k)
    (h : (kthChainNRA M S g k).Run c w c') : w = [] := by
  cases h with
  | nil => rfl
  | cons hs _ =>
    obtain ⟨t, ht, hsrc, -, -, -, -⟩ := hs
    have ht' : KthChainRule S g k t := ht
    simp only [KthChainRule] at ht'
    rw [hsrc] at ht'
    rcases ht' with h | h | h | h <;> omega

/-- From a counting state `i` with stored atom `b`, a run reaches the accepting state iff the rest
of the word has length `k - i` and its last atom `x` satisfies `R b x`. -/
theorem kthChainNRA_count_iff {g : QFFormula Sig 1} {k : ℕ} {R : Atom → Atom → Prop}
    (hg : ∀ b x, QFFormula.evalPartial M (fun _ => some b) x g ↔ R b x) (b : Atom)
    (w : List (S × Atom)) {c : Config (Fin (k + 1)) Atom 1} (hc1 : 1 ≤ c.state.val)
    (hck : c.state.val + 1 ≤ k) (hregs : c.regs = fun _ => some b) :
    (∃ c', (kthChainNRA M S g k).Run c w c' ∧ c'.state.val = k) ↔
      ∃ v q, w = v ++ [q] ∧ v.length + c.state.val + 1 = k ∧ R b q.2 := by
  induction w generalizing c with
  | nil =>
    constructor
    · rintro ⟨c', hr, hc'⟩
      cases hr
      omega
    · rintro ⟨v, q, h, -⟩
      cases v <;> cases h
  | cons p w ih =>
    constructor
    · rintro ⟨c', hr, hc'⟩
      cases hr with
      | @cons _ c₁ _ _ _ hs hr =>
        obtain ⟨t, ht, hsrc, -, hdst, hgd, hreg⟩ := hs
        rcases ht with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h2, hgt, hst, hd⟩ | ⟨h1, hgt, hst, hd⟩
        · rw [hsrc] at h1; omega
        · rw [hsrc] at h1; omega
        · rw [hst] at hreg
          change c₁.regs = c.regs at hreg
          have h₁ : c₁.state.val = c.state.val + 1 := by rw [← hdst, hd, hsrc]
          obtain ⟨v, q, rfl, hv, hR⟩ :=
            (ih (c := c₁) (by omega) (by rw [hsrc] at h2; omega) (hreg.trans hregs)).mp
              ⟨c', hr, hc'⟩
          exact ⟨p :: v, q, rfl, by simp; omega, hR⟩
        · have hfin : c₁.state.val = k := by rw [← hdst, hd]
          have hw := kthChainNRA_run_of_final (by omega) hfin hr
          subst hw
          rw [hgt, hregs] at hgd
          exact ⟨[], p, rfl, by rw [hsrc] at h1; simp; omega, (hg b p.2).mp hgd⟩
    · rintro ⟨v, q, hw, hv, hR⟩
      cases v with
      | nil =>
        obtain ⟨hpq, rfl⟩ := List.cons.inj hw
        subst hpq
        refine ⟨⟨⟨k, by omega⟩, c.regs⟩, .cons (c₁ := ⟨⟨k, by omega⟩, c.regs⟩)
          ⟨⟨c.state, p.1, g, none, ⟨k, by omega⟩⟩,
          Or.inr (Or.inr (Or.inr ⟨by simp at hv; omega, rfl, rfl, rfl⟩)), rfl, rfl, rfl,
          by rw [hregs]; exact (hg b p.2).mpr hR, rfl⟩ (.nil _), rfl⟩
      | cons x v =>
        obtain ⟨hpx, rfl⟩ := List.cons.inj hw
        subst hpx
        simp only [List.length_cons] at hv
        let c₁ : Config (Fin (k + 1)) Atom 1 := ⟨⟨c.state.val + 1, by omega⟩, c.regs⟩
        obtain ⟨c', hr, hc'⟩ :=
          (ih (c := c₁) (by simp [c₁]) (by simp [c₁]; omega) hregs).mpr
            ⟨v, q, rfl, by simp [c₁]; omega, hR⟩
        exact ⟨c', .cons (c₁ := c₁) ⟨⟨c.state, p.1, .top, none, c₁.state⟩,
          Or.inr (Or.inr (Or.inl ⟨hc1, show c.state.val + 2 ≤ k by omega, rfl, rfl, rfl⟩)),
          rfl, rfl, rfl,
          QFFormula.evalPartial_top _ _, rfl⟩ hr, hc'⟩

/-- **Example 5**: for `k ≥ 2`, the chain automaton with final guard `g` recognizes
`kthLastRel R k`, where `R b x` is the meaning of `g` for stored atom `b` and current atom `x`. -/
theorem kthChainNRA_language {g : QFFormula Sig 1} {k : ℕ} (hk : 2 ≤ k)
    {R : Atom → Atom → Prop}
    (hg : ∀ b x, QFFormula.evalPartial M (fun _ => some b) x g ↔ R b x) :
    (kthChainNRA M S g k).language = (kthLastRel R k : Language (S × Atom)) := by
  have hzero : ∀ (w : List (S × Atom)),
      (∃ c', (kthChainNRA M S g k).Run (Config.init 0) w c' ∧ c'.state.val = k) ↔
        w ∈ (kthLastRel R k : Language (S × Atom)) := by
    intro w
    induction w with
    | nil =>
      constructor
      · rintro ⟨c', hr, hc'⟩
        cases hr
        change 0 = k at hc'
        omega
      · rintro ⟨u, p, v, q, h, -⟩
        cases u <;> cases h
    | cons x w ih =>
      constructor
      · rintro ⟨c', hr, hc'⟩
        cases hr with
        | @cons _ c₁ _ _ _ hs hr =>
          obtain ⟨t, ht, hsrc, -, hdst, -, hreg⟩ := hs
          rcases ht with ⟨-, -, hst, hd⟩ | ⟨-, -, hst, hd⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
          · rw [hst] at hreg
            have hc₁ : c₁ = Config.init 0 :=
              Config.ext (Fin.ext (by rw [← hdst, hd]; rfl)) hreg
            subst hc₁
            obtain ⟨u, p, v, q, rfl, hv, hR⟩ := ih.mp ⟨c', hr, hc'⟩
            exact ⟨x :: u, p, v, q, rfl, hv, hR⟩
          · rw [hst] at hreg
            have h₁ : c₁.state.val = 1 := by rw [← hdst, hd]
            obtain ⟨v, q, rfl, hv, hR⟩ := (kthChainNRA_count_iff hg x.2 w (c := c₁) (by omega)
              (by omega) (hreg.trans (update_some_zero _ _))).mp ⟨c', hr, hc'⟩
            exact ⟨[], x, v, q, rfl, by omega, hR⟩
          · have h0 : (t.src : ℕ) = 0 := by rw [hsrc]; rfl
            omega
          · have h0 : (t.src : ℕ) = 0 := by rw [hsrc]; rfl
            omega
      · rintro ⟨u, p, v, q, hw, hv, hR⟩
        cases u with
        | nil =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj hw
          let c₁ : Config (Fin (k + 1)) Atom 1 := ⟨⟨1, by omega⟩, fun _ => some x.2⟩
          obtain ⟨c', hr, hc'⟩ := (kthChainNRA_count_iff hg x.2 (v ++ [q]) (c := c₁) le_rfl
            (by simp [c₁]; omega) rfl).mpr ⟨v, q, rfl, by simp [c₁]; omega, hR⟩
          exact ⟨c', .cons ⟨⟨0, x.1, .top, some 0, c₁.state⟩,
            Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩), rfl, rfl, rfl, QFFormula.evalPartial_top _ _,
            (update_some_zero _ _).symm⟩ hr, hc'⟩
        | cons y u =>
          obtain ⟨hxy, rfl⟩ := List.cons.inj hw
          subst hxy
          obtain ⟨c', hr, hc'⟩ := ih.mpr ⟨u, p, v, q, rfl, hv, hR⟩
          exact ⟨c', .cons ⟨⟨0, x.1, .top, none, 0⟩, Or.inl ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
            QFFormula.evalPartial_top _ _, rfl⟩ hr, hc'⟩
  ext w
  rw [RegisterAutomaton.mem_language_iff, ← hzero]
  constructor
  · rintro ⟨q₀, hq₀, c, hr, hc⟩
    change q₀ = 0 at hq₀
    subst hq₀
    exact ⟨c, hr, hc⟩
  · rintro ⟨c, hr, hc⟩
    exact ⟨0, rfl, c, hr, hc⟩

/-- **Example 5**: for `k ≥ 2`, the chain automaton with guard `x = x₁` recognizes
`kthLastEqLast k`. -/
theorem kthChainNRA_eq_language {k : ℕ} (hk : 2 ≤ k) :
    (kthChainNRA M S (regEqGuard Sig) k).language = (kthLastEqLast k : Language (S × Atom)) :=
  kthChainNRA_language hk fun _ _ => evalPartial_regEqGuard.trans eq_comm

/-- For `k ≥ 2`, the chain automaton with guard `x ≠ x₁` recognizes `kthLastRel (· ≠ ·) k`, the
words of length at least `k` whose `k`-th last atom differs from the last atom. -/
theorem kthChainNRA_ne_language {k : ℕ} (hk : 2 ≤ k) :
    (kthChainNRA M S (regNeGuard Sig) k).language =
      (kthLastRel (· ≠ ·) k : Language (S × Atom)) :=
  kthChainNRA_language hk fun _ _ => evalPartial_regNeGuard.trans ne_comm

end Chain

/-! ### Short words -/

section Short

variable {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom) (S : Type*) [Finite S]

/-- A counter with states `0, …, k - 1`, all accepting, recognizing the words of length less than
`k` (for `k ≥ 1`). -/
def shortWordsNRA (k : ℕ) (hk : 1 ≤ k) : RegisterAutomaton M S (Fin k) 1 where
  init := {⟨0, hk⟩}
  accept := Set.univ
  rules := {t | t.guard = .top ∧ t.store = none ∧ t.dst.val = t.src.val + 1}
  rules_finite := by
    refine (Set.finite_range fun x : Fin k × S × Fin k =>
      (⟨x.1, x.2.1, .top, none, x.2.2⟩ : TransitionRule (Fin k) S Sig 1)).subset ?_
    rintro ⟨src, s, guard, store, dst⟩ ⟨hg, hs, -⟩
    simp only at hg hs
    subst hg hs
    exact ⟨(src, s, dst), rfl⟩

variable {M S}

theorem shortWordsNRA_run_iff {k : ℕ} {hk : 1 ≤ k} (w : List (S × Atom))
    (c : Config (Fin k) Atom 1) :
    (∃ c', (shortWordsNRA M S k hk).Run c w c') ↔ c.state.val + w.length < k := by
  induction w generalizing c with
  | nil => exact ⟨fun _ => by simp, fun _ => ⟨c, .nil c⟩⟩
  | cons p w ih =>
    constructor
    · rintro ⟨c', hr⟩
      cases hr with
      | @cons _ c₁ _ _ _ hs hr =>
        obtain ⟨t, ⟨-, -, hd⟩, hsrc, -, hdst, -, -⟩ := hs
        have h := (ih c₁).mp ⟨c', hr⟩
        rw [← hdst, hd, hsrc] at h
        simp only [List.length_cons]
        omega
    · intro h
      simp only [List.length_cons] at h
      let c₁ : Config (Fin k) Atom 1 := ⟨⟨c.state.val + 1, by omega⟩, c.regs⟩
      obtain ⟨c', hr⟩ := (ih c₁).mpr (by simp [c₁]; omega)
      exact ⟨c', .cons (c₁ := c₁) ⟨⟨c.state, p.1, .top, none, c₁.state⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl,
        rfl,
        QFFormula.evalPartial_top _ _, rfl⟩ hr⟩

theorem shortWordsNRA_language {k : ℕ} (hk : 1 ≤ k) :
    (shortWordsNRA M S k hk).language = (shortWords k : Language (S × Atom)) := by
  ext w
  rw [RegisterAutomaton.mem_language_iff]
  constructor
  · rintro ⟨q₀, hq₀, c, hr, -⟩
    change q₀ = ⟨0, hk⟩ at hq₀
    subst hq₀
    exact mem_shortWords.mpr (by simpa [Config.init] using (shortWordsNRA_run_iff w _).mp ⟨c, hr⟩)
  · intro hw
    rw [mem_shortWords] at hw
    obtain ⟨c, hr⟩ := (shortWordsNRA_run_iff (hk := hk) w (Config.init ⟨0, hk⟩)).mpr
      (by simpa [Config.init] using hw)
    exact ⟨_, rfl, c, hr, Set.mem_univ _⟩

end Short

/-! ### An explicit deterministic automaton with `k` registers -/

section ExplicitDRA

variable {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom) (S : Type*) [Finite S]

/-- The successor of a position counter modulo `k`. -/
def finSuccMod {k : ℕ} (j : Fin k) : Fin k :=
  ⟨(j.val + 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩

/-- The guard `x = xᵢ`: the current atom equals the content of register `i`. -/
def regEqAt (Sig : ℕ → Type*) {r : ℕ} (i : Fin r) : QFFormula Sig r :=
  .eq none (some i)

variable {M} in
theorem evalPartial_regEqAt {r : ℕ} {a : Fin r → Option Atom} {x : Atom} {i : Fin r} :
    QFFormula.evalPartial M a x (regEqAt Sig i) ↔ a i = some x := by
  cases h : a i with
  | none => simp [QFFormula.evalPartial, QFFormula.usedRegs, regEqAt, h]
  | some b =>
    simp only [QFFormula.evalPartial, QFFormula.evalTotal, QFFormula.evalVar, QFFormula.usedRegs,
      regEqAt, h, Option.getD_some, Option.some.injEq]
    constructor
    · exact fun hx => hx.2.symm
    · exact fun hx => ⟨by simp [h], hx.symm⟩

variable {M} in
theorem evalPartial_neg_regEqAt {r : ℕ} {a : Fin r → Option Atom} {x b : Atom} {i : Fin r}
    (hb : a i = some b) :
    QFFormula.evalPartial M a x (.neg (regEqAt Sig i)) ↔ x ≠ b := by
  simp [QFFormula.evalPartial, QFFormula.evalTotal, QFFormula.evalVar, QFFormula.usedRegs,
    regEqAt, hb]

/-- **Example 5**: a deterministic automaton with `k` registers for `kthLastEqLast k`. A control
state `(j, full, acc)` holds the number `j` of letters read so far modulo `k`, whether at least
`k - 1` letters have been read, and whether the word read so far is accepted. Register `i` holds
the letter at the latest position congruent to `i` modulo `k`; before overwriting register `j`,
the automaton compares the current letter with register `j + 1 mod k`, which holds the letter that
becomes the `k`-th last one. -/
def kthLastDRA (k : ℕ) (hk : 2 ≤ k) : RegisterAutomaton M S (Fin k × Bool × Bool) k where
  init := {(⟨0, by omega⟩, false, false)}
  accept := {q | q.2.2 = true}
  rules := ⋃ s : S, ⋃ j : Fin k, ⋃ acc : Bool,
    {⟨(j, false, acc), s, .top, some j, (finSuccMod j, decide (j.val + 2 = k), false)⟩,
      ⟨(j, true, acc), s, regEqAt Sig (finSuccMod j), some j, (finSuccMod j, true, true)⟩,
      ⟨(j, true, acc), s, .neg (regEqAt Sig (finSuccMod j)), some j,
        (finSuccMod j, true, false)⟩}
  rules_finite := Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Set.finite_iUnion fun _ =>
    ((Set.finite_singleton _).insert _).insert _

variable {M S}

theorem mem_kthLastDRA_rules {k : ℕ} {hk : 2 ≤ k}
    {t : TransitionRule (Fin k × Bool × Bool) S Sig k} :
    t ∈ (kthLastDRA M S k hk).rules ↔ ∃ (s : S) (j : Fin k) (acc : Bool),
      t = ⟨(j, false, acc), s, .top, some j, (finSuccMod j, decide (j.val + 2 = k), false)⟩ ∨
        t = ⟨(j, true, acc), s, regEqAt Sig (finSuccMod j), some j, (finSuccMod j, true, true)⟩ ∨
        t = ⟨(j, true, acc), s, .neg (regEqAt Sig (finSuccMod j)), some j,
          (finSuccMod j, true, false)⟩ := by
  simp [kthLastDRA]

omit [Finite S] in
theorem append_singleton_mem_kthLastEqLast {k : ℕ} (hk : 2 ≤ k) {w : List (S × Atom)}
    {x : S × Atom} :
    w ++ [x] ∈ (kthLastEqLast k : Language (S × Atom)) ↔
      ∃ h : k ≤ w.length + 1, (w[w.length + 1 - k]'(by omega)).2 = x.2 := by
  rw [kthLastEqLast, mem_kthLastRel_iff_getElem hk]
  simp only [List.length_append, List.length_singleton]
  have e₁ : ∀ (h : k ≤ w.length + 1) h',
      (w ++ [x])[w.length + 1 - k]'h' = w[w.length + 1 - k]'(by omega) :=
    fun _ _ => List.getElem_append_left (by omega)
  have e₂ : ∀ h', (w ++ [x])[w.length + 1 - 1]'h' = x := fun _ => by simp
  constructor
  · rintro ⟨h, hR⟩
    rw [e₁ h, e₂] at hR
    exact ⟨h, hR⟩
  · rintro ⟨h, hR⟩
    refine ⟨h, ?_⟩
    rw [e₁ h, e₂]
    exact hR

/-- The invariant of `kthLastDRA` after reading `w`. -/
def KthLastDRAInv (k : ℕ) (w : List (S × Atom)) (c : Config (Fin k × Bool × Bool) Atom k) :
    Prop :=
  c.state.1.val = w.length % k ∧ (c.state.2.1 = true ↔ k ≤ w.length + 1) ∧
    (∀ m (hm : m < w.length) (hmk : w.length < m + k),
      c.regs ⟨m % k, Nat.mod_lt _ (by omega)⟩ = some (w[m]'hm).2) ∧
    (c.state.2.2 = true ↔ w ∈ (kthLastEqLast k : Language (S × Atom)))

omit [Finite S] in
theorem kthLastDRA_init_inv {k : ℕ} (hk : 2 ≤ k) :
    KthLastDRAInv k ([] : List (S × Atom))
      (Config.init ((⟨0, by omega⟩ : Fin k), false, false)) := by
  refine ⟨by simp [Config.init], ?_, fun m hm => absurd hm (Nat.not_lt_zero _), ?_⟩
  · simp only [Config.init, List.length_nil, zero_add, Bool.false_eq_true, false_iff]
    omega
  · simp only [Config.init, Bool.false_eq_true, false_iff]
    rw [kthLastEqLast, mem_kthLastRel_iff_getElem hk]
    rintro ⟨h, -⟩
    simp at h
    omega

theorem finSuccMod_val {k : ℕ} {j : Fin k} {n : ℕ} (hj : j.val = n % k) :
    (finSuccMod j).val = (n + 1) % k := by
  simp only [finSuccMod, hj, Nat.mod_add_mod]

omit [Finite S] in
/-- Let `k ≥ 2`, let `j` be the length of `w` modulo `k`, let `k ≤ |w| + 1`, and let register
`m % k` hold the atom of `w[m]` for every position `m < |w|` with `|w| < m + k`. Then register
`finSuccMod j` holds the atom of `w[|w| + 1 - k]`, the position that becomes the `k`-th last one
after one letter is appended to `w`. -/
private theorem kthLastDRA_reg_succ {k : ℕ} (hk : 2 ≤ k) {w : List (S × Atom)} {j : Fin k}
    {regs : Fin k → Option Atom} (hj : j.val = w.length % k) (hge : k ≤ w.length + 1)
    (hregs : ∀ m (hm : m < w.length), w.length < m + k →
      regs ⟨m % k, Nat.mod_lt _ (by omega)⟩ = some (w[m]'hm).2) :
    regs (finSuccMod j) = some (w[w.length + 1 - k]'(by omega)).2 := by
  have hidx : (⟨(w.length + 1 - k) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = finSuccMod j := by
    apply Fin.ext
    rw [finSuccMod_val hj]
    exact (Nat.sub_modulus_modEq_iff hge).2 (Nat.ModEq.refl (w.length + 1))
  rw [← hidx]
  exact hregs (w.length + 1 - k) (by omega) (by omega)

/-- One step preserves the invariant. -/
theorem kthLastDRA_step_inv {k : ℕ} {hk : 2 ≤ k} {w : List (S × Atom)} {x : S × Atom}
    {c₁ c : Config (Fin k × Bool × Bool) Atom k} (hinv : KthLastDRAInv k w c₁)
    (hs : (kthLastDRA M S k hk).Step c₁ x c) : KthLastDRAInv k (w ++ [x]) c := by
  obtain ⟨⟨j₁, f₁, a₁⟩, regs₁⟩ := c₁
  obtain ⟨⟨j₂, f₂, a₂⟩, regs₂⟩ := c
  obtain ⟨hj, hf, hregs₁, -⟩ := hinv
  change j₁.val = w.length % k at hj
  change f₁ = true ↔ k ≤ w.length + 1 at hf
  change ∀ m (hm : m < w.length) (hmk : w.length < m + k),
    regs₁ ⟨m % k, Nat.mod_lt _ (by omega)⟩ = some (w[m]'hm).2 at hregs₁
  obtain ⟨t, ht, hsrc, -, hdst, hg, hregs⟩ := hs
  set n := w.length with hn
  have hstore : ∀ j : Fin k, (j, f₁, a₁) = t.src → t.store = some j →
      regs₂ = Function.update regs₁ j (some x.2) → j = j₁ →
      ∀ m (hm : m < (w ++ [x]).length) (hmk : (w ++ [x]).length < m + k),
        regs₂ ⟨m % k, Nat.mod_lt _ (by omega)⟩ = some ((w ++ [x])[m]'hm).2 := by
    intro j _ _ hreg hjj m hm hmk
    subst hjj
    simp only [List.length_append, List.length_singleton] at hm hmk
    rw [hreg]
    by_cases hmn : m = n
    · subst hmn
      have : (⟨w.length % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j := Fin.ext hj.symm
      rw [this, Function.update_self]
      change some x.2 = some ((w ++ [x])[w.length]'(by simp)).2
      simp
    · have hne : (⟨m % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ≠ j := by
        intro h
        have hmod : m % k = n % k := by rw [← hj]; exact congrArg Fin.val h
        have := Nat.sub_mod_eq_zero_of_mod_eq hmod.symm
        rw [Nat.mod_eq_of_lt (by omega)] at this
        omega
      rw [Function.update_of_ne hne, hregs₁ m (by omega) (by omega),
        List.getElem_append_left (by omega)]
  have hlen : (w ++ [x]).length = n + 1 := by simp [hn]
  obtain ⟨s, j, acc, rfl | rfl | rfl⟩ := mem_kthLastDRA_rules.mp ht <;>
    simp only [Prod.mk.injEq] at hsrc hdst <;>
    obtain ⟨rfl, rfl, rfl⟩ := hsrc <;> obtain ⟨rfl, rfl, rfl⟩ := hdst <;>
    change regs₂ = Function.update regs₁ j (some x.2) at hregs
  · -- Fewer than `k - 1` letters read so far.
    have hlt : n + 1 < k := by
      by_contra h
      exact Bool.false_ne_true (hf.mpr (by omega))
    refine ⟨?_, ?_, hstore j rfl rfl hregs rfl, ?_⟩
    · change (finSuccMod j).val = (w ++ [x]).length % k
      rw [finSuccMod_val hj, hlen]
    · change decide (j.val + 2 = k) = true ↔ k ≤ (w ++ [x]).length + 1
      rw [hj, Nat.mod_eq_of_lt (by omega), hlen, decide_eq_true_iff]
      omega
    · change false = true ↔ _
      rw [append_singleton_mem_kthLastEqLast hk]
      simp only [Bool.false_eq_true, false_iff, not_exists]
      intro h
      omega
  all_goals
    have hge : k ≤ n + 1 := hf.mp rfl
    have hreg' := kthLastDRA_reg_succ hk hj hge hregs₁
    refine ⟨?_, ?_, hstore j rfl rfl hregs rfl, ?_⟩
    · change (finSuccMod j).val = (w ++ [x]).length % k
      rw [finSuccMod_val hj, hlen]
    · change true = true ↔ k ≤ (w ++ [x]).length + 1
      rw [hlen]
      exact ⟨fun _ => by omega, fun _ => rfl⟩
  · -- The current letter equals the letter that becomes the `k`-th last one.
    have hx := (evalPartial_regEqAt).mp hg
    change regs₁ (finSuccMod j) = some x.2 at hx
    rw [hreg'] at hx
    change true = true ↔ _
    rw [append_singleton_mem_kthLastEqLast hk]
    exact ⟨fun _ => ⟨hge, Option.some.inj hx⟩, fun _ => rfl⟩
  · -- The current letter differs from it.
    have hx := (evalPartial_neg_regEqAt hreg').mp hg
    change false = true ↔ _
    rw [append_singleton_mem_kthLastEqLast hk]
    simp only [Bool.false_eq_true, false_iff, not_exists]
    exact fun _ h => hx h.symm

/-- From every configuration satisfying the invariant, every letter can be read. -/
theorem kthLastDRA_exists_step {k : ℕ} {hk : 2 ≤ k} {w : List (S × Atom)} (x : S × Atom)
    {c₁ : Config (Fin k × Bool × Bool) Atom k} (hinv : KthLastDRAInv k w c₁) :
    ∃ c, (kthLastDRA M S k hk).Step c₁ x c := by
  obtain ⟨⟨j, f, a⟩, regs⟩ := c₁
  obtain ⟨hj, hf, hregs, -⟩ := hinv
  change j.val = w.length % k at hj
  change f = true ↔ k ≤ w.length + 1 at hf
  cases f with
  | false =>
    exact ⟨⟨(finSuccMod j, decide (j.val + 2 = k), false), Config.update regs (some j) x.2⟩,
      ⟨_, mem_kthLastDRA_rules.mpr ⟨x.1, j, a, Or.inl rfl⟩, rfl, rfl, rfl,
      QFFormula.evalPartial_top _ _, rfl⟩⟩
  | true =>
    have hge : k ≤ w.length + 1 := hf.mp rfl
    set b := (w[w.length + 1 - k]'(by omega)).2
    have hb : regs (finSuccMod j) = some b := kthLastDRA_reg_succ hk hj hge hregs
    by_cases hxb : x.2 = b
    · exact ⟨⟨(finSuccMod j, true, true), Config.update regs (some j) x.2⟩,
        ⟨_, mem_kthLastDRA_rules.mpr ⟨x.1, j, a, Or.inr (Or.inl rfl)⟩, rfl, rfl, rfl,
        evalPartial_regEqAt.mpr (hb.trans (congrArg some hxb.symm)), rfl⟩⟩
    · exact ⟨⟨(finSuccMod j, true, false), Config.update regs (some j) x.2⟩,
        ⟨_, mem_kthLastDRA_rules.mpr ⟨x.1, j, a, Or.inr (Or.inr rfl)⟩, rfl, rfl, rfl,
        (evalPartial_neg_regEqAt hb).mpr hxb, rfl⟩⟩

theorem kthLastDRA_run_inv {k : ℕ} {hk : 2 ≤ k} {w : List (S × Atom)}
    {c : Config (Fin k × Bool × Bool) Atom k}
    (hr : (kthLastDRA M S k hk).Run (Config.init (⟨0, by omega⟩, false, false)) w c) :
    KthLastDRAInv k w c := by
  induction w using List.reverseRecOn generalizing c with
  | nil =>
    cases hr
    exact kthLastDRA_init_inv hk
  | append_singleton w x ih =>
    obtain ⟨c₁, h₁, h₂⟩ := RegisterAutomaton.run_append_iff.mp hr
    cases h₂ with
    | cons hs hnil =>
      cases hnil
      exact kthLastDRA_step_inv (ih h₁) hs

theorem kthLastDRA_exists_run {k : ℕ} (hk : 2 ≤ k) (w : List (S × Atom)) :
    ∃ c, (kthLastDRA M S k hk).Run (Config.init (⟨0, by omega⟩, false, false)) w c := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨_, .nil _⟩
  | append_singleton w x ih =>
    obtain ⟨c₁, h₁⟩ := ih
    obtain ⟨c, hs⟩ := kthLastDRA_exists_step (hk := hk) x (kthLastDRA_run_inv h₁)
    exact ⟨c, h₁.append (.cons hs (.nil _))⟩

/-- **Example 5**: `kthLastDRA` recognizes exactly `kthLastEqLast k`. -/
theorem kthLastDRA_language {k : ℕ} (hk : 2 ≤ k) :
    (kthLastDRA M S k hk).language = (kthLastEqLast k : Language (S × Atom)) := by
  ext w
  rw [RegisterAutomaton.mem_language_iff]
  constructor
  · rintro ⟨q₀, hq₀, c, hr, hc⟩
    change q₀ = _ at hq₀
    subst hq₀
    exact (kthLastDRA_run_inv hr).2.2.2.mp hc
  · intro hw
    obtain ⟨c, hr⟩ := kthLastDRA_exists_run (M := M) (S := S) hk w
    exact ⟨_, rfl, c, hr, (kthLastDRA_run_inv hr).2.2.2.mpr hw⟩

/-- **Example 5**: `kthLastDRA` is deterministic. -/
theorem kthLastDRA_isDeterministic {k : ℕ} (hk : 2 ≤ k) :
    (kthLastDRA M S k hk).IsDeterministic := by
  refine ⟨⟨_, rfl, fun _ h => h⟩, ?_⟩
  intro t₁ ht₁ t₂ ht₂ hsrc _ hsat
  obtain ⟨s₁, j₁, a₁, rfl | rfl | rfl⟩ := mem_kthLastDRA_rules.mp ht₁ <;>
    obtain ⟨s₂, j₂, a₂, rfl | rfl | rfl⟩ := mem_kthLastDRA_rules.mp ht₂ <;>
    simp only [Prod.mk.injEq] at hsrc <;> obtain ⟨rfl, hf, -⟩ := hsrc
  all_goals first
    | exact ⟨rfl, rfl⟩
    | (cases hf; done)
    | (obtain ⟨reg, x, h⟩ := hsat
       simp [QFFormula.evalTotal, regEqAt] at h)

/-- **Example 5**: for `k ≥ 2`, `kthLastEqLast k` is recognized by a deterministic automaton with
`k` registers over every relational structure. -/
theorem exists_kRegister_dra_kthLastEqLast {k : ℕ} (hk : 2 ≤ k) :
    ∃ (Q : Type) (_ : Finite Q) (A : RegisterAutomaton M S Q k),
      A.IsDeterministic ∧ A.language = (kthLastEqLast k : Language (S × Atom)) :=
  ⟨Fin k × Bool × Bool, inferInstance, kthLastDRA M S k hk, kthLastDRA_isDeterministic hk,
    kthLastDRA_language hk⟩

end ExplicitDRA

/-! ### Recognizability of Example 5 and its complement -/

section Recognizability

variable {Sig : ℕ → Type*} {Atom : Type*} {M : RelStructure Sig Atom} {S : Type*} [Finite S]

/-- **Example 5**: for `k ≥ 2`, `kthLastEqLast k` is recognized by a one-register nondeterministic
automaton. -/
theorem isOneNRARecognizable_kthLastEqLast {k : ℕ} (hk : 2 ≤ k) :
    IsOneNRARecognizable M (kthLastEqLast k : Language (S × Atom)) :=
  ⟨Fin (k + 1), inferInstance, kthChainNRA M S (regEqGuard Sig) k, kthChainNRA_eq_language hk⟩

/-- **Example 5**: for `k ≥ 2`, the complement of `kthLastEqLast k` is recognized by a one-register
nondeterministic automaton. -/
theorem isOneNRARecognizable_compl_kthLastEqLast {k : ℕ} (hk : 2 ≤ k) :
    IsOneNRARecognizable M (kthLastEqLast k : Language (S × Atom))ᶜ := by
  refine ⟨Fin (k + 1) ⊕ Fin k, inferInstance,
    (kthChainNRA M S (regNeGuard Sig) k).sum (shortWordsNRA M S k (by omega)), ?_⟩
  rw [RegisterAutomaton.language_sum, kthChainNRA_ne_language hk, shortWordsNRA_language,
    compl_kthLastEqLast hk]

/-- **Example 5**: over equality atoms on an infinite type, `kthLastEqLast k` and its complement
are deterministically recognizable for every `k ≥ 2`, as Theorem 1 predicts. -/
theorem isDRARecognizable_kthLastEqLast {Atom : Type*} [Infinite Atom] {k : ℕ} (hk : 2 ≤ k) :
    IsDRARecognizable (eqStructure Atom) (kthLastEqLast k : Language (S × Atom)) ∧
      IsDRARecognizable (eqStructure Atom) (kthLastEqLast k : Language (S × Atom))ᶜ := by
  have h₁ := isOneNRARecognizable_kthLastEqLast (M := eqStructure Atom) (S := S) hk
  have h₂ := isOneNRARecognizable_compl_kthLastEqLast (M := eqStructure Atom) (S := S) hk
  obtain ⟨Q₁, _, A, hA⟩ := h₁
  obtain ⟨Q₂, _, B, hB⟩ := h₂
  exact nra_and_coNra_imp_dra (hA ▸ isNRARecognizable_of_finite Nat.zero_lt_one A)
    (hB ▸ isNRARecognizable_of_finite Nat.zero_lt_one B)

end Recognizability

end Cslib.Automata.Register
