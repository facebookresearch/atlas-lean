/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Safra/Piterman determinization of Büchi automata
-/
module

public import CSLibExt.Foundations.Data.OmegaSequence.Parity
public import Cslib.Computability.Automata.NA.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Infix

/-!
# Safra–Piterman determinization of Büchi automata

`safra_piterman_wanted` constructs a deterministic max-parity automaton equivalent
to a nondeterministic Büchi automaton, with at most `2 ^ O(n log n)` states.

The construction assigns each reachable Büchi state to a node in an ordered
tree. Older siblings take precedence when several branches reach the same state.
A node that survives all ancestor resets turns green and drops its descendants if its
label is nonempty and covered by its children. Compaction preserves the age order of
surviving names. The oldest green or unstable old name determines the priority, with
instability winning ties. If no old node turns green or becomes unstable, the priority is `1`.

An accepting Büchi run eventually stays in a stable branch that turns green
infinitely often. Conversely, a stable green branch supplies an accepting path
through the finite layers of selected transitions. Parent and owner tables
bound the state space, giving the constant `5`.
-/

@[expose] public section

namespace Cslib.SafraDeterminizationWanted

open Cslib.Automata.NA
open Cslib.Automata.ωAcceptor

/-- A deterministic parity automaton: a single start state, a deterministic
transition function, and a priority for each state. Its language is the set of
words whose unique run satisfies the max-parity condition. -/
structure DetParity (State Symbol : Type*) where
  /-- The unique start state. -/
  start : State
  /-- The deterministic transition function. -/
  trans : State → Symbol → State
  /-- The priority of each state. -/
  priority : State → ℕ

namespace DetParity

variable {State Symbol : Type*}

/-- The unique run of a deterministic parity automaton on a word. -/
def run (d : DetParity State Symbol) (xs : ωSequence Symbol) : ℕ → State
  | 0 => d.start
  | n + 1 => d.trans (run d xs n) (xs n)

/-- The language of a deterministic parity automaton: the words whose unique run
has even maximal recurring priority. -/
def language (d : DetParity State Symbol) : ωLanguage Symbol :=
  {xs | Cslib.ωSequence.ParityEven (((run d xs : ℕ → State) : ωSequence State).map
    d.priority)}

end DetParity

open Filter

private abbrev Address := List ℕ

private abbrev Owners (n : ℕ) := Fin n → Option Address

private def key (p : Address) : ℕ := p.getLast?.getD 0

@[simp] private theorem key_nil : key [] = 0 := rfl

@[simp] private theorem key_snoc (p : Address) (i : ℕ) : key (p ++ [i]) = i := by
  simp [key, List.getLast?_append]

/-- The state `q` is in the label of `p` when its owner is a descendant of `p`. -/
private def InLabel {n : ℕ} (f : Owners n) (p : Address) (q : Fin n) : Prop :=
  ∃ w, f q = some w ∧ p <+: w

private def Node {n : ℕ} (f : Owners n) (p : Address) : Prop :=
  p = [] ∨ ∃ q, InLabel f p q

private theorem Node.prefix {n : ℕ} {f : Owners n} {p w : Address}
    (hw : Node f w) (hp : p <+: w) : Node f p := by
  rcases hw with rfl | ⟨q, u, hu, hw⟩
  · exact Or.inl (List.prefix_nil.mp hp)
  · exact Or.inr ⟨q, u, hu, hp.trans hw⟩

private theorem Node.of_owner {n : ℕ} {f : Owners n} {q : Fin n} {p : Address}
    (h : f q = some p) : Node f p :=
  Or.inr ⟨q, p, h, List.prefix_refl _⟩

private structure Shape {n : ℕ} (f : Owners n) : Prop where
  increasing : ∀ p i, Node f (p ++ [i]) → key p < i
  unique : ∀ {p w}, Node f p → Node f w → key p = key w → p = w

private structure Valid {n : ℕ} (f : Owners n) : Prop extends Shape f where
  occupied : ∀ {p}, Node f p → p ≠ [] → ∃ q, f q = some p
  bounded : ∀ {p}, Node f p → key p ≤ n

private abbrev Tree (n : ℕ) := {f : Owners n // Valid f}

private theorem snoc_cases (p : Address) : p = [] ∨ ∃ w i, p = w ++ [i] :=
  by simpa only [List.concat_eq_append] using List.eq_nil_or_concat p

private theorem prefix_eq {p w : Address} (hp : p <+: w) (hw : w <+: p) : p = w :=
  hp.eq_of_length (Nat.le_antisymm hp.length_le hw.length_le)

private theorem snoc_inj {p w : Address} {i j : ℕ} (h : p ++ [i] = w ++ [j]) :
    p = w ∧ i = j := by
  have hij : i = j := by simpa using congrArg key h
  subst j
  exact ⟨List.append_cancel_right h, rfl⟩

private theorem prefix_snoc_cases {p w : Address} {i : ℕ} (h : p <+: w ++ [i]) :
    p <+: w ∨ p = w ++ [i] := by
  by_cases hl : p.length ≤ w.length
  · exact Or.inl (List.prefix_of_prefix_length_le h (List.prefix_append _ _) hl)
  · exact Or.inr (h.eq_of_length (by have := h.length_le; simp at *; omega))

/-- Older children take precedence, and a descendant takes precedence over an ancestor. -/
private def Preferred (p w : Address) : Prop :=
  p = w ∨ List.Lex (fun i j : ℕ => j < i) p w

private theorem preferred_total (p w : Address) : Preferred p w ∨ Preferred w p := by
  by_cases hp : List.Lex (fun i j : ℕ => j < i) p w
  · exact Or.inl (Or.inr hp)
  by_cases hw : List.Lex (fun i j : ℕ => j < i) w p
  · exact Or.inr (Or.inr hw)
  exact Or.inl (Or.inl (List.lex_trichotomous (fun a b h₁ h₂ => by omega) hw hp))

private theorem Preferred.trans {p w u : Address} (h : Preferred p w) (g : Preferred w u) :
    Preferred p u := by
  rcases h with rfl | h
  · exact g
  rcases g with rfl | g
  · exact Or.inr h
  exact Or.inr (List.lex_trans (fun h₁ h₂ => Nat.lt_trans h₂ h₁) h g)

private theorem preferred_child {p v w : Address} {i : ℕ}
    (hv : p ++ [i] <+: v) (hw : p <+: w) (h : Preferred v w) :
    ∃ j ≤ i, p ++ [j] <+: w := by
  obtain ⟨vs, rfl⟩ := hv
  obtain ⟨ws, rfl⟩ := hw
  rw [List.append_assoc] at h
  induction p with
  | nil =>
    change Preferred (i :: vs) ws at h
    cases ws with
    | nil =>
      rcases h with h | h
      · simp at h
      · exact (List.not_lex_nil h).elim
    | cons j js =>
      refine ⟨j, ?_, ⟨js, rfl⟩⟩
      rcases h with h | h
      · exact le_of_eq (List.cons.inj h).1.symm
      · rcases List.cons_lex_cons_iff.mp h with hlt | ⟨heq, -⟩
        · exact hlt.le
        · exact heq.symm.le
  | cons a p ih =>
    have hrest : Preferred (p ++ (i :: vs)) (p ++ ws) := by
      rcases h with h | h
      · exact Or.inl (List.cons.inj h).2
      · change List.Lex _ (a :: (p ++ (i :: vs))) (a :: (p ++ ws)) at h
        rcases List.cons_lex_cons_iff.mp h with hlt | ⟨-, hrest⟩
        · exact (Nat.lt_irrefl _ hlt).elim
        · exact Or.inr hrest
    obtain ⟨j, hj, hp⟩ := ih hrest
    exact ⟨j, hj, (List.prefix_cons_inj a).mpr hp⟩

private theorem exists_preferred (s : Finset Address) (hs : s.Nonempty) :
    ∃ p ∈ s, ∀ w ∈ s, Preferred w p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert u s _ ih =>
    by_cases h : s.Nonempty
    · obtain ⟨p, hp, hmax⟩ := ih h
      rcases preferred_total u p with hup | hpu
      · refine ⟨p, Finset.mem_insert_of_mem hp, fun w hw => ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hup
        · exact hmax w hw
      · refine ⟨u, Finset.mem_insert_self _ _, fun w hw => ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Or.inl rfl
        · exact (hmax w hw).trans hpu
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨u, by simp, by simp [Preferred]⟩

private noncomputable def extendCandidate {n k : ℕ} (a : Buchi (Fin n) (Fin k))
    (r : Fin n) (p : Address) : Address := by
  classical
  exact if r ∈ a.accept then p ++ [n + 1 + key p] else p

/-- A transition to an accepting state extends the candidate by a fresh youngest child. -/
private noncomputable def candidate {n k : ℕ} (a : Buchi (Fin n) (Fin k))
    (f : Owners n) (b : Fin k) (q r : Fin n) : Option Address := by
  classical
  exact if a.Tr q b r then (f q).map (extendCandidate a r) else none

private theorem candidate_eq_some {n k : ℕ} {a : Buchi (Fin n) (Fin k)}
    {f : Owners n} {b : Fin k} {q r : Fin n} {w : Address} :
    candidate a f b q r = some w ↔
      ∃ p, f q = some p ∧ a.Tr q b r ∧
        w = extendCandidate a r p := by
  classical
  by_cases ht : a.Tr q b r
  · cases hp : f q <;> simp [candidate, ht, hp, eq_comm]
  · simp [candidate, ht]

private noncomputable def candidates {n k : ℕ} (a : Buchi (Fin n) (Fin k))
    (f : Owners n) (b : Fin k) (r : Fin n) : Finset Address :=
  Finset.univ.biUnion fun q => (candidate a f b q r).toList.toFinset

private theorem mem_candidates {n k : ℕ} {a : Buchi (Fin n) (Fin k)}
    {f : Owners n} {b : Fin k} {r : Fin n} {w : Address} :
    w ∈ candidates a f b r ↔ ∃ q, candidate a f b q r = some w := by
  classical
  simp [candidates, Option.mem_toList]

/-- Choose the oldest surviving branch containing each new state. -/
private noncomputable def selected {n k : ℕ} (a : Buchi (Fin n) (Fin k))
    (f : Owners n) (b : Fin k) : Owners n := fun r => by
  classical
  exact if h : (candidates a f b r).Nonempty then
    some (exists_preferred _ h).choose else none

private theorem selected_spec {n k : ℕ} {a : Buchi (Fin n) (Fin k)}
    {f : Owners n} {b : Fin k} {r : Fin n} {w : Address}
    (h : selected a f b r = some w) :
    (∃ q, candidate a f b q r = some w) ∧
      ∀ q v, candidate a f b q r = some v → Preferred v w := by
  classical
  unfold selected at h
  split at h
  · obtain rfl := Option.some.inj h.symm
    rename_i hs
    exact ⟨mem_candidates.mp (exists_preferred _ hs).choose_spec.1,
      fun q _ hv => (exists_preferred _ hs).choose_spec.2 _ (mem_candidates.mpr ⟨q, hv⟩)⟩
  · contradiction

private theorem selected_exists {n k : ℕ} {a : Buchi (Fin n) (Fin k)}
    {f : Owners n} {b : Fin k} {q r : Fin n} {v : Address}
    (h : candidate a f b q r = some v) : ∃ w, selected a f b r = some w := by
  classical
  have hs : (candidates a f b r).Nonempty := ⟨v, mem_candidates.mpr ⟨q, h⟩⟩
  simp [selected, hs]

private def Unowned {n : ℕ} (f : Owners n) (p : Address) : Prop :=
  ∀ q, f q ≠ some p

private theorem stop_exists {n : ℕ} (f : Owners n) (w : Address) :
    ∃ i, i = w.length ∨ (i < w.length ∧ Unowned f (w.take i)) :=
  ⟨w.length, Or.inl rfl⟩

/-- Reset a branch at its first node that has no state of its own. -/
private noncomputable def cut {n : ℕ} (f : Owners n) (w : Address) : Address := by
  classical
  exact w.take (Nat.find (stop_exists f w))

private theorem cut_spec {n : ℕ} {f : Owners n} {w : Address} :
    cut f w <+: w ∧ (cut f w = w ∨ Unowned f (cut f w)) ∧
      ∀ p, p <+: cut f w → p ≠ cut f w → ¬ Unowned f p := by
  classical
  unfold cut
  let h := stop_exists f w
  change w.take (Nat.find h) <+: w ∧
    (w.take (Nat.find h) = w ∨ Unowned f (w.take (Nat.find h))) ∧ _
  have hb : Nat.find h ≤ w.length := Nat.find_min' h (Or.inl rfl)
  refine ⟨List.take_prefix _ _, ?_, ?_⟩
  · rcases Nat.find_spec h with he | ⟨-, he⟩
    · exact Or.inl (by simp [he])
    · exact Or.inr he
  · intro p hp hne hu
    have hpw := hp.trans (List.take_prefix (Nat.find h) w)
    have hl : p.length < Nat.find h := by
      have hh := hp.length_le
      rw [List.length_take, Nat.min_eq_left hb] at hh
      refine lt_of_le_of_ne hh fun he => hne (hp.eq_of_length ?_)
      simpa [List.length_take, Nat.min_eq_left hb] using he
    exact (Nat.not_lt_of_ge (Nat.find_min' h
      (Or.inr ⟨lt_of_lt_of_le hl hb, (List.prefix_iff_eq_take.mp hpw) ▸ hu⟩))) hl

private noncomputable def retained {n : ℕ} (f : Owners n) : Owners n :=
  fun q => (f q).map (cut f)

private theorem retained_prefix {n : ℕ} {f : Owners n} {p : Address} :
    Node (retained f) p → Node f p := by
  rintro (rfl | ⟨q, w, hw, hp⟩)
  · exact Or.inl rfl
  · cases hq : f q with
    | none => simp [retained, hq] at hw
    | some u =>
      have he : cut f u = w := by simpa [retained, hq] using hw
      subst w
      exact Or.inr ⟨q, u, hq, hp.trans cut_spec.1⟩

private theorem retained_occupied {n : ℕ} {f : Owners n} {p : Address}
    (hp : Node (retained f) p) (hne : p ≠ []) : ∃ q, retained f q = some p := by
  obtain ⟨q, w, hw, hpw⟩ := hp.resolve_left hne
  by_cases he : p = w
  · exact ⟨q, he.symm ▸ hw⟩
  · cases hq : f q with
    | none => simp [retained, hq] at hw
    | some u =>
      have hc : cut f u = w := by simpa [retained, hq] using hw
      subst w
      have ho : ¬ Unowned f p := cut_spec.2.2 p hpw he
      obtain ⟨r, hr⟩ : ∃ r, f r = some p := by
        simpa only [Unowned, not_forall, not_not] using ho
      have hcut : cut f p = p := by
        by_contra hlt
        rcases (cut_spec (f := f) (w := p)).2.1.resolve_left hlt with hstop
        have hpre : cut f p <+: cut f u := cut_spec.1.trans hpw
        have hneq : cut f p ≠ cut f u :=
          fun hh => he (prefix_eq hpw (hh ▸ cut_spec.1))
        exact cut_spec.2.2 _ hpre hneq hstop
      exact ⟨r, by simp [retained, hr, hcut]⟩

private theorem cut_extends {n : ℕ} {f : Owners n} {p w : Address}
    (hp : p <+: w) (ha : ∀ u, u <+: p → u ≠ p → ¬ Unowned f u) :
    p <+: cut f w := by
  rcases List.prefix_or_prefix_of_prefix hp (cut_spec (f := f)).1 with h | h
  · exact h
  by_cases he : cut f w = p
  · exact he ▸ List.prefix_refl _
  have hne : cut f w ≠ w := fun hh => he (prefix_eq h (by rw [hh]; exact hp))
  exact ((ha _ h he) ((cut_spec (w := w)).2.1.resolve_left hne)).elim

private theorem retained_ancestors_owned {n : ℕ} {f : Owners n} {p : Address}
    (hp : Node (retained f) p) {u : Address} (hu : u <+: p) (hne : u ≠ p) :
    ¬ Unowned f u := by
  rcases hp with rfl | ⟨q, w, hw, hp⟩
  · exact (hne (List.prefix_nil.mp hu)).elim
  cases hq : f q with
  | none => simp [retained, hq] at hw
  | some v =>
    have hc : cut f v = w := by simpa [retained, hq] using hw
    subst w
    exact cut_spec.2.2 _ (hu.trans hp) fun h =>
      hne (prefix_eq hu (h ▸ hp))

/-- A green node keeps its own label and discards all strict descendants. -/
private def Green {n : ℕ} (f : Owners n) (p : Address) : Prop :=
  Node (retained f) p ∧ Unowned f p ∧ ∃ q, InLabel f p q

private theorem green_cut {n : ℕ} {f : Owners n} {p w : Address}
    (hg : Green f p) (hp : p <+: cut f w) : cut f w = p := by
  by_contra hne
  exact cut_spec.2.2 _ hp (Ne.symm hne) hg.2.1

private theorem selected_node {n k : ℕ} {a : Buchi (Fin n) (Fin k)} {f : Owners n}
    {b : Fin k} {p : Address} (hp : Node (selected a f b) p) :
    Node f p ∨ ∃ u, Node f u ∧ p = u ++ [n + 1 + key u] := by
  classical
  rcases hp with rfl | ⟨r, w, hw, hpre⟩
  · exact Or.inl (Or.inl rfl)
  obtain ⟨q, hq⟩ := (selected_spec hw).1
  obtain ⟨u, hu, -, rfl⟩ := candidate_eq_some.mp hq
  have hn := Node.of_owner hu
  by_cases ha : r ∈ a.accept
  · simp only [extendCandidate, ite_eq_left ha] at hpre
    rcases prefix_snoc_cases hpre with h | rfl
    · exact Or.inl (hn.prefix h)
    · exact Or.inr ⟨u, hn, rfl⟩
  · simp only [extendCandidate, ite_eq_right ha] at hpre
    exact Or.inl (hn.prefix hpre)

private theorem selected_shape {n k : ℕ} (a : Buchi (Fin n) (Fin k)) (f : Tree n)
    (b : Fin k) : Shape (selected a f.1 b) := by
  constructor
  · intro p i hp
    rcases selected_node hp with hp | ⟨u, -, he⟩
    · exact f.2.increasing p i hp
    · obtain ⟨rfl, rfl⟩ := snoc_inj he
      omega
  · intro p w hp hw he
    rcases selected_node hp with hp' | ⟨p, hp', rfl⟩ <;>
      rcases selected_node hw with hw' | ⟨w, hw', rfl⟩
    · exact f.2.unique hp' hw' he
    · have hb := f.2.bounded hp'
      simp only [key_snoc] at he
      omega
    · have hb := f.2.bounded hw'
      simp only [key_snoc] at he
      omega
    · simp only [key_snoc] at he
      rw [f.2.unique hp' hw' (by omega : key p = key w)]

private theorem Shape.key_mono {n : ℕ} {f : Owners n} (hf : Shape f)
    {p w : Address} (hw : Node f w) (h : p <+: w) : key p ≤ key w := by
  obtain ⟨s, rfl⟩ := h
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s i ih =>
    rw [← List.append_assoc] at hw ⊢
    exact (ih (hw.prefix (List.prefix_append _ _))).trans
      (key_snoc _ _ ▸ (hf.increasing _ _ hw).le)

private theorem Shape.key_pos {n : ℕ} {f : Owners n} (hf : Shape f)
    {p : Address} (hp : Node f p) (hne : p ≠ []) : 0 < key p := by
  obtain ⟨u, i, rfl⟩ := (snoc_cases p).resolve_left hne
  rw [key_snoc]
  exact Nat.zero_lt_of_lt (hf.increasing u i hp)

private noncomputable def keys {n : ℕ} (f : Owners n) : Finset ℕ :=
  insert 0 (Finset.univ.biUnion fun q =>
    ((f q).toList.flatMap fun p => p.inits.map key).toFinset)

private theorem mem_keys {n : ℕ} {f : Owners n} {i : ℕ} :
    i ∈ keys f ↔ ∃ p, Node f p ∧ key p = i := by
  classical
  simp only [keys, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
    List.mem_toFinset, List.mem_flatMap, List.mem_map, Option.mem_toList, List.mem_inits]
  constructor
  · rintro (rfl | ⟨q, w, hw, p, hp, rfl⟩)
    · exact ⟨[], Or.inl rfl, rfl⟩
    · exact ⟨p, Or.inr ⟨q, w, hw, hp⟩, rfl⟩
  · rintro ⟨p, rfl | ⟨q, w, hw, hp⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨q, w, hw, p, hp, rfl⟩

private theorem key_mem {n : ℕ} {f : Owners n} {p : Address} (hp : Node f p) :
    key p ∈ keys f :=
  mem_keys.mpr ⟨p, hp, rfl⟩

private theorem mem_node_keys {n : ℕ} {f : Owners n} {p : Address} (hp : Node f p)
    {i : ℕ} (hi : i ∈ p) : i ∈ keys f := by
  obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp hi
  have hpre : u ++ [i] <+: u ++ i :: v := ⟨v, by simp⟩
  simpa using key_mem (hp.prefix hpre)

private theorem le_key_of_mem {n : ℕ} {f : Owners n} (hf : Shape f)
    {p : Address} (hp : Node f p) {i : ℕ} (hi : i ∈ p) : i ≤ key p := by
  obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp hi
  have hpre : u ++ [i] <+: u ++ i :: v := ⟨v, by simp⟩
  simpa using hf.key_mono hp hpre

private theorem keys_card {n : ℕ} {f : Owners n}
    (hocc : ∀ {p}, Node f p → p ≠ [] → ∃ q, f q = some p) : (keys f).card ≤ n + 1 := by
  classical
  let ownerKey (q : Fin n) := ((f q).map key).getD 0
  have hs : keys f ⊆ insert 0 (Finset.univ.image ownerKey) := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := mem_keys.mp hi
    by_cases hne : p = []
    · simp [hne]
    · obtain ⟨q, hq⟩ := hocc hp hne
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨q, Finset.mem_univ _, by simp [ownerKey, hq]⟩)
  calc
    (keys f).card ≤ (insert 0 (Finset.univ.image ownerKey)).card := Finset.card_le_card hs
    _ ≤ (Finset.univ.image ownerKey).card + 1 := Finset.card_insert_le _ _
    _ ≤ n + 1 := by
      have h : (Finset.univ.image ownerKey).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_image_le
      simpa using Nat.succ_le_succ h

/-- Compact names preserve age order by replacing a name with the number of smaller live names. -/
private noncomputable def rank {n : ℕ} (f : Owners n) (i : ℕ) : ℕ :=
  ((keys f).filter (· < i)).card

@[simp] private theorem rank_zero {n : ℕ} (f : Owners n) : rank f 0 = 0 := by
  simp [rank]

private theorem rank_subset {n : ℕ} (f : Owners n) (i : ℕ) :
    (keys f).filter (· < i) ⊆ Finset.range i := by
  intro j hj
  exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2

private theorem rank_le {n : ℕ} (f : Owners n) (i : ℕ) : rank f i ≤ i := by
  simpa [rank] using Finset.card_le_card (rank_subset f i)

private theorem rank_eq_iff {n : ℕ} {f : Owners n} {i : ℕ} :
    rank f i = i ↔ ∀ j < i, j ∈ keys f := by
  constructor
  · intro he j hj
    have hset : (keys f).filter (· < i) = Finset.range i := by
      refine Finset.eq_of_subset_of_card_le (rank_subset f i) ?_
      simpa [rank] using he.ge
    exact (Finset.mem_filter.mp (hset ▸ Finset.mem_range.mpr hj)).1
  · intro hall
    have hs : Finset.range i ⊆ (keys f).filter (· < i) := fun j hj =>
      Finset.mem_filter.mpr ⟨hall j (Finset.mem_range.mp hj), Finset.mem_range.mp hj⟩
    exact le_antisymm (rank_le _ _) (by simpa [rank] using Finset.card_le_card hs)

private theorem rank_lt {n : ℕ} {f : Owners n} {i j : ℕ}
    (hi : i ∈ keys f) (hij : i < j) : rank f i < rank f j := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro l hl
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hl).1,
      (Finset.mem_filter.mp hl).2.trans hij⟩
  · intro he
    have hm : i ∈ (keys f).filter (· < j) := Finset.mem_filter.mpr ⟨hi, hij⟩
    rw [← he] at hm
    exact (Nat.lt_irrefl i) (Finset.mem_filter.mp hm).2

private theorem rank_inj {n : ℕ} {f : Owners n} {i j : ℕ}
    (hi : i ∈ keys f) (hj : j ∈ keys f) (he : rank f i = rank f j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (ne_of_lt (rank_lt hi h) he).elim
  · exact h
  · exact (ne_of_lt (rank_lt hj h) he.symm).elim

private theorem rank_lt_card {n : ℕ} {f : Owners n} {i : ℕ} (hi : i ∈ keys f) :
    rank f i < (keys f).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun he => ?_⟩
  rw [← he] at hi
  exact (Nat.lt_irrefl i) (Finset.mem_filter.mp hi).2

private noncomputable def compact {n : ℕ} (f : Owners n) : Owners n :=
  fun q => (f q).map (List.map (rank f))

private theorem key_map_rank {n : ℕ} (f : Owners n) (p : Address) :
    key (p.map (rank f)) = rank f (key p) := by
  rcases snoc_cases p with rfl | ⟨w, i, rfl⟩ <;> simp

private theorem compact_node {n : ℕ} {f : Owners n} {p : Address} (hp : Node f p) :
    Node (compact f) (p.map (rank f)) := by
  rcases hp with rfl | ⟨q, w, hw, hp⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨q, w.map (rank f), by simp [compact, hw], hp.map _⟩

private theorem node_compact {n : ℕ} {f : Owners n} {p : Address} (hp : Node (compact f) p) :
    ∃ w, Node f w ∧ w.map (rank f) = p := by
  rcases hp with rfl | ⟨q, w, hw, hp⟩
  · exact ⟨[], Or.inl rfl, rfl⟩
  cases hf : f q with
  | none => simp [compact, hf] at hw
  | some v =>
    have h : v.map (rank f) = w := by simpa [compact, hf] using hw
    subst w
    refine ⟨v.take p.length, (Node.of_owner hf).prefix (List.take_prefix _ _), ?_⟩
    rw [List.map_take, ← List.prefix_iff_eq_take.mp hp]

private theorem map_rank_prefix {n : ℕ} {f : Owners n} {p w : Address}
    (hp : ∀ i ∈ p, i ∈ keys f) (hw : ∀ i ∈ w, i ∈ keys f)
    (h : p.map (rank f) <+: w.map (rank f)) : p <+: w := by
  induction p generalizing w with
  | nil => exact List.nil_prefix
  | cons i p ih =>
    cases w with
    | nil => simp at h
    | cons j w =>
      have hpre := List.prefix_iff_eq_take.mp h
      have hij : i = j := by
        apply rank_inj (hp i (by simp)) (hw j (by simp))
        exact (List.cons.inj hpre).1
      subst j
      apply (List.prefix_cons_inj i).mpr
      exact ih (fun l hl => hp l (by simp [hl])) (fun l hl => hw l (by simp [hl]))
        ((List.prefix_cons_inj _).mp h)

private theorem compact_valid {n : ℕ} {f : Owners n} (hf : Shape f)
    (hocc : ∀ {p}, Node f p → p ≠ [] → ∃ q, f q = some p) : Valid (compact f) := by
  constructor
  · constructor
    · intro p i hp
      obtain ⟨w, hw, he⟩ := node_compact hp
      rcases snoc_cases w with rfl | ⟨u, j, rfl⟩
      · simp at he
      · simp only [List.map_append, List.map_cons, List.map_nil] at he
        obtain ⟨rfl, rfl⟩ := snoc_inj he.symm
        rw [key_map_rank]
        exact rank_lt (key_mem (hw.prefix (List.prefix_append _ _))) (hf.increasing _ _ hw)
    · intro p w hp hw he
      obtain ⟨u, hu, rfl⟩ := node_compact hp
      obtain ⟨v, hv, rfl⟩ := node_compact hw
      simp only [key_map_rank] at he
      rw [hf.unique hu hv (rank_inj (key_mem hu) (key_mem hv) he)]
  · intro p hp hn
    obtain ⟨w, hw, rfl⟩ := node_compact hp
    obtain ⟨q, hq⟩ := hocc hw (fun h => hn (by simp [h]))
    exact ⟨q, by simp [compact, hq]⟩
  · intro p hp
    obtain ⟨w, hw, rfl⟩ := node_compact hp
    rw [key_map_rank]
    exact Nat.lt_succ_iff.mp ((rank_lt_card (key_mem hw)).trans_le (keys_card hocc))

private theorem rank_fixed_below {n : ℕ} {f : Owners n} {i j : ℕ}
    (hi : rank f i = i) (hj : j ≤ i) : rank f j = j :=
  rank_eq_iff.mpr fun l hl => rank_eq_iff.mp hi l (hl.trans_le hj)

private theorem map_rank_fixed {n : ℕ} {f : Owners n} (hf : Shape f)
    {p : Address} (hp : Node f p) (he : rank f (key p) = key p) :
    p.map (rank f) = p := by
  conv_rhs => rw [← List.map_id p]
  exact List.map_congr_left fun i hi => rank_fixed_below he (le_key_of_mem hf hp hi)

private theorem compact_label {n : ℕ} {f : Owners n} {p : Address} {q : Fin n}
    (hp : Node f p) :
    InLabel (compact f) (p.map (rank f)) q ↔ InLabel f p q := by
  constructor
  · rintro ⟨w, hw, hpre⟩
    cases hq : f q with
    | none => simp [compact, hq] at hw
    | some v =>
      have he : v.map (rank f) = w := by simpa [compact, hq] using hw
      subst w
      exact ⟨v, hq, map_rank_prefix (fun _ => mem_node_keys hp)
        (fun _ => mem_node_keys (Node.of_owner hq)) hpre⟩
  · rintro ⟨w, hw, hpre⟩
    exact ⟨w.map (rank f), by simp [compact, hw], hpre.map _⟩

private theorem retained_shape {n : ℕ} {f : Owners n} (h : Shape f) : Shape (retained f) :=
  ⟨fun p i hp => h.increasing p i (retained_prefix hp),
    fun hp hw he => h.unique (retained_prefix hp) (retained_prefix hw) he⟩

private noncomputable def startTree {n k : ℕ} (a : Buchi (Fin n) (Fin k)) : Tree n := by
  classical
  let f : Owners n := fun q => if q ∈ a.start then some [] else none
  have hn : ∀ p, Node f p → p = [] := by
    rintro p (rfl | ⟨q, w, hw, hp⟩)
    · rfl
    by_cases h : q ∈ a.start
    · have he : ([] : Address) = w := by simpa [f, h] using hw
      exact List.prefix_nil.mp (he.symm ▸ hp)
    · simp [f, h] at hw
  refine ⟨f, ⟨⟨fun p i hp => ?_, fun hp hw _ => (hn _ hp).trans (hn _ hw).symm⟩,
    fun hp hne => (hne (hn _ hp)).elim, fun hp => by rw [hn _ hp, key_nil]; omega⟩⟩
  have hh := congrArg List.length (hn _ hp)
  simp at hh

private theorem start_label {n k : ℕ} {a : Buchi (Fin n) (Fin k)} {q : Fin n} :
    InLabel (startTree a).1 [] q ↔ q ∈ a.start := by
  classical
  simp [InLabel, startTree]

private noncomputable def nextTree {n k : ℕ} (a : Buchi (Fin n) (Fin k))
    (f : Tree n) (b : Fin k) : Tree n :=
  ⟨compact (retained (selected a f.1 b)),
    compact_valid (retained_shape (selected_shape a f b)) retained_occupied⟩

/-- A node is stable in a step when it survives with the same name. -/
private def Stable {n : ℕ} (g : Owners n) (p : Address) : Prop :=
  Node (retained g) p ∧ rank (retained g) (key p) = key p

private theorem stable_map {n : ℕ} {g : Owners n} {p : Address}
    (hg : Shape g) (hs : Stable g p) : p.map (rank (retained g)) = p :=
  map_rank_fixed (retained_shape hg) hs.1 hs.2

private theorem stable_node {n k : ℕ} {a : Buchi (Fin n) (Fin k)}
    {f : Tree n} {b : Fin k} {p : Address} (hs : Stable (selected a f.1 b) p) :
    Node (nextTree a f b).1 p := by
  have hp := compact_node hs.1
  rw [stable_map (selected_shape a f b) hs] at hp
  exact hp

private theorem stable_label {n k : ℕ} {a : Buchi (Fin n) (Fin k)}
    {f : Tree n} {b : Fin k} {p : Address} {q : Fin n}
    (hs : Stable (selected a f.1 b) p) :
    InLabel (nextTree a f b).1 p q ↔
      ∃ w, selected a f.1 b q = some w ∧ p <+: cut (selected a f.1 b) w := by
  have hc := compact_label (q := q) hs.1
  rw [stable_map (selected_shape a f b) hs] at hc
  change InLabel (compact (retained (selected a f.1 b))) p q ↔ _
  rw [hc]
  cases hq : selected a f.1 b q <;> simp [InLabel, retained, hq]

private theorem stable_owner {n k : ℕ} {a : Buchi (Fin n) (Fin k)}
    {f : Tree n} {b : Fin k} {p w : Address} {q : Fin n}
    (hs : Stable (selected a f.1 b) p) (hq : selected a f.1 b q = some w)
    (hc : cut (selected a f.1 b) w = p) : (nextTree a f b).1 q = some p := by
  change compact (retained (selected a f.1 b)) q = _
  simp [compact, retained, hq, hc, stable_map (selected_shape a f b) hs]

private theorem root_stable {n : ℕ} (g : Owners n) : Stable g [] :=
  ⟨Or.inl rfl, rank_zero _⟩

private theorem lower_stable {n : ℕ} {f g : Owners n}
    {p w : Address} (hs : Stable g p)
    (hlt : key w < key p) (hu : ∀ u, Node (retained g) u → Node f u ∨ key u > key p)
    (hf : Shape f) (hwf : Node f w) : Stable g w := by
  obtain ⟨u, hu', he⟩ := mem_keys.mp (rank_eq_iff.mp hs.2 _ hlt)
  have hn : Node f u := (hu u hu').resolve_right (by omega)
  obtain rfl := hf.unique hn hwf he
  exact ⟨hu', rank_fixed_below hs.2 hlt.le⟩

/-- The oldest green or unstable node decides the priority, with instability winning ties. -/
private def Event {n : ℕ} (f g : Owners n) (v : ℕ) : Prop :=
  v = 1 ∨ ∃ p, Node f p ∧
    ((v = 2 * (n + 1 - key p) ∧ Green g p) ∨
      (v = 2 * (n + 1 - key p) + 1 ∧ ¬ Stable g p))

private noncomputable def stepPriority {n : ℕ} (f g : Owners n) : ℕ := by
  classical
  exact Nat.findGreatest (Event f g) (2 * (n + 1) + 1)

private theorem priority_bound {n : ℕ} (f g : Owners n) :
    stepPriority f g ≤ 2 * (n + 1) + 1 := by
  classical
  exact Nat.findGreatest_le _

private theorem event_le_priority {n : ℕ} {f g : Owners n} {v : ℕ}
    (he : Event f g v) : v ≤ stepPriority f g := by
  classical
  apply Nat.le_findGreatest _ he
  rcases he with rfl | ⟨p, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ <;> omega

private theorem priority_event {n : ℕ} (f g : Owners n) : Event f g (stepPriority f g) := by
  classical
  unfold stepPriority
  exact Nat.findGreatest_spec (m := 1) (by omega) (Or.inl rfl)

private theorem green_has_owner {n : ℕ} {g : Owners n} {p : Address}
    (hg : Green g p) : ∃ q, retained g q = some p := by
  obtain ⟨q, w, hw, hp⟩ := hg.2.2
  have hh := cut_extends hp (fun _ hu hne => retained_ancestors_owned hg.1 hu hne)
  exact ⟨q, by simp [retained, hw, green_cut hg hh]⟩

private theorem cut_child {n : ℕ} {g : Owners n} {p w : Address} {j : ℕ}
    (hs : Stable g p) (hng : ¬ Green g p) (hq : ∃ q, g q = some w)
    (hp : p ++ [j] <+: w) : p ++ [j] <+: cut g w := by
  apply cut_extends hp
  intro u hu hne
  have hup := (prefix_snoc_cases hu).resolve_right hne
  by_cases he : u = p
  · subst u
    intro hun
    obtain ⟨q, hq⟩ := hq
    exact hng ⟨hs.1, hun, q, w, hq, (List.prefix_append _ _).trans hp⟩
  · exact retained_ancestors_owned hs.1 hup he

private theorem prefix_candidate {n k : ℕ} {a : Buchi (Fin n) (Fin k)}
    {q : Fin n} {p u : Address} (hb : key p ≤ n) (hp : p <+: extendCandidate a q u) :
    p <+: u := by
  classical
  unfold extendCandidate at hp
  split at hp
  · rcases prefix_snoc_cases hp with h | he
    · exact h
    · rw [he, key_snoc] at hb
      omega
  · exact hp

private theorem candidate_prefix {n k : ℕ} {a : Buchi (Fin n) (Fin k)}
    {q : Fin n} {p u : Address} (hp : p <+: u) : p <+: extendCandidate a q u := by
  classical
  unfold extendCandidate
  split
  · exact hp.trans (List.prefix_append _ _)
  · exact hp

private theorem follow_child {n k : ℕ} {a : Buchi (Fin n) (Fin k)}
    {f : Tree n} {b : Fin k} {p v : Address} {q r : Fin n} {i : ℕ}
    (hs : Stable (selected a f.1 b) p) (hng : ¬ Green (selected a f.1 b) p)
    (hr : InLabel (nextTree a f b).1 p r)
    (hc : candidate a f.1 b q r = some v) (hv : p ++ [i] <+: v) :
    ∃ j ≤ i, InLabel (nextTree a f b).1 (p ++ [j]) r ∧
      (j = i → Stable (selected a f.1 b) (p ++ [i])) := by
  obtain ⟨w, hw, hcut⟩ := (stable_label hs).mp hr
  obtain ⟨j, hji, hp⟩ := preferred_child hv (hcut.trans cut_spec.1) ((selected_spec hw).2 _ _ hc)
  have hpre := cut_child hs hng ⟨r, hw⟩ hp
  let g := retained (selected a f.1 b)
  have hl : InLabel g (p ++ [j]) r := ⟨_, by simp [g, retained, hw], hpre⟩
  refine ⟨rank g j, (rank_le g j).trans hji, ?_, ?_⟩
  · have h := (compact_label (Or.inr ⟨r, hl⟩)).mpr hl
    have hmap : p.map (rank g) = p := stable_map (selected_shape a f b) hs
    change InLabel (compact g) _ _
    simpa only [List.map_append, List.map_cons, List.map_nil, hmap] using h
  · intro he
    have hle := rank_le g j
    have heq : j = i := by omega
    subst j
    exact ⟨Or.inr ⟨r, hl⟩, by simpa only [key_snoc] using he⟩

private theorem Shape.length_le_key {n : ℕ} {f : Owners n} (h : Shape f)
    {p : Address} (hp : Node f p) : p.length ≤ key p := by
  induction p using List.reverseRecOn with
  | nil => simp
  | append_singleton u i ih =>
    have hlt := h.increasing _ _ hp
    have hle := ih (hp.prefix (List.prefix_append _ _))
    simp only [List.length_append, List.length_cons, List.length_nil, key_snoc]
    omega

private theorem stable_older {n k : ℕ} {a : Buchi (Fin n) (Fin k)} {f : Tree n} {b : Fin k}
    {p w : Address} (hp : Node f.1 p) (hw : Node f.1 w)
    (hs : Stable (selected a f.1 b) p) (hle : key w ≤ key p) :
    Stable (selected a f.1 b) w := by
  rcases lt_or_eq_of_le hle with hlt | he
  · apply lower_stable hs hlt _ f.2.toShape hw
    intro u hu
    rcases selected_node (retained_prefix hu) with ho | ⟨v, -, rfl⟩
    · exact Or.inl ho
    · have hb := f.2.bounded hp
      simp only [key_snoc]
      omega
  · simpa only [f.2.unique hw hp he] using hs

/-! ## Acceptance along the deterministic run -/

private noncomputable def trees {n k : ℕ} (a : Buchi (Fin n) (Fin k))
    (x : ωSequence (Fin k)) : ℕ → Tree n
  | 0 => startTree a
  | t + 1 => nextTree a (trees a x t) (x t)

private noncomputable def rawAt {n k : ℕ} (a : Buchi (Fin n) (Fin k))
    (x : ωSequence (Fin k)) (t : ℕ) : Owners n :=
  selected a (trees a x t).1 (x t)

private noncomputable def colors {n k : ℕ} (a : Buchi (Fin n) (Fin k))
    (x : ωSequence (Fin k)) : ℕ → ℕ
  | 0 => 1
  | t + 1 => stepPriority (trees a x t).1 (rawAt a x t)

private theorem colors_bound {n k : ℕ} (a : Buchi (Fin n) (Fin k))
    (x : ωSequence (Fin k)) (t : ℕ) : colors a x t ≤ 2 * (n + 1) + 1 := by
  cases t with
  | zero => simp [colors]
  | succ t => exact priority_bound _ _

private def Covers {n k : ℕ} (a : Buchi (Fin n) (Fin k)) (x : ωSequence (Fin k))
    (ss : ωSequence (Fin n)) (p : Address) : Prop :=
  ∃ T, ∀ t ≥ T, InLabel (trees a x t).1 p (ss t) ∧ Stable (rawAt a x t) p

private theorem covers_root {n k : ℕ} {a : Buchi (Fin n) (Fin k)} {x : ωSequence (Fin k)}
    {ss : ωSequence (Fin n)} (hr : a.Run x ss) : Covers a x ss [] := by
  refine ⟨0, fun t _ => ⟨?_, root_stable _⟩⟩
  induction t with
  | zero => exact start_label.mpr hr.start
  | succ t ih =>
    obtain ⟨p, hp, -⟩ := ih (Nat.zero_le _)
    obtain ⟨w, hw⟩ := selected_exists
      (candidate_eq_some.mpr ⟨p, hp, hr.trans t, rfl⟩)
    exact (stable_label (root_stable _)).mpr ⟨w, hw, List.nil_prefix⟩

private theorem label_child_after_accept {n k : ℕ} {a : Buchi (Fin n) (Fin k)}
    {x : ωSequence (Fin k)} {ss : ωSequence (Fin n)} {p : Address} {t : ℕ}
    (hr : a.Run x ss) (hs : Stable (rawAt a x t) p) (hng : ¬ Green (rawAt a x t) p)
    (hp : InLabel (trees a x t).1 p (ss t))
    (hp' : InLabel (trees a x (t + 1)).1 p (ss (t + 1)))
    (ha : ss (t + 1) ∈ a.accept) :
    ∃ j, InLabel (trees a x (t + 1)).1 (p ++ [j]) (ss (t + 1)) := by
  classical
  obtain ⟨u, hu, hpu⟩ := hp
  have hc : candidate a (trees a x t).1 (x t) (ss t) (ss (t + 1)) =
      some (extendCandidate a (ss (t + 1)) u) :=
    candidate_eq_some.mpr ⟨u, hu, hr.trans t, rfl⟩
  have hf : ∃ i, p ++ [i] <+: extendCandidate a (ss (t + 1)) u := by
    simp only [extendCandidate, ite_eq_left ha]
    obtain ⟨v, rfl⟩ := hpu
    cases v with
    | nil => exact ⟨n + 1 + key p, by simp⟩
    | cons i v => exact ⟨i, ⟨v ++ [n + 1 + key (p ++ i :: v)], by simp⟩⟩
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, -, hm, -⟩ := follow_child hs hng hp' hc hi
  exact ⟨j, hm⟩

private theorem label_child_after_step {n k : ℕ} {a : Buchi (Fin n) (Fin k)}
    {x : ωSequence (Fin k)} {ss : ωSequence (Fin n)} {p : Address} {t i : ℕ}
    (hr : a.Run x ss) (hs : Stable (rawAt a x t) p) (hng : ¬ Green (rawAt a x t) p)
    (hp' : InLabel (trees a x (t + 1)).1 p (ss (t + 1)))
    (hi : InLabel (trees a x t).1 (p ++ [i]) (ss t)) :
    ∃ j ≤ i, InLabel (trees a x (t + 1)).1 (p ++ [j]) (ss (t + 1)) ∧
      (j = i → Stable (rawAt a x t) (p ++ [i])) := by
  obtain ⟨u, hu, hpre⟩ := hi
  exact follow_child hs hng hp' (candidate_eq_some.mpr ⟨u, hu, hr.trans t, rfl⟩)
    (candidate_prefix hpre)

private theorem covers_child {n k : ℕ} {a : Buchi (Fin n) (Fin k)}
    {x : ωSequence (Fin k)} {ss : ωSequence (Fin n)} {p : Address}
    (hr : a.Run x ss) (ha : ∃ᶠ t in atTop, ss t ∈ a.accept) (hc : Covers a x ss p)
    (hng : ¬ ∃ᶠ t in atTop, Green (rawAt a x t) p) :
    ∃ j, Covers a x ss (p ++ [j]) := by
  classical
  obtain ⟨T, hT⟩ := hc
  obtain ⟨U, hU⟩ := eventually_atTop.mp (not_frequently.mp hng)
  obtain ⟨l, hl, hacc⟩ := frequently_atTop.mp ha (max T U + 1)
  let t := l - 1
  have htl : t + 1 = l := by dsimp [t]; omega
  have htT : T ≤ t := by dsimp [t]; omega
  have htU : U ≤ t := by dsimp [t]; omega
  obtain ⟨i, hi⟩ := label_child_after_accept hr (hT t htT).2 (hU t htU)
    (hT t htT).1 (hT (t + 1) (by omega)).1 (htl ▸ hacc)
  let P (j : ℕ) := ∃ u ≥ t + 1, InLabel (trees a x u).1 (p ++ [j]) (ss u)
  have hP : ∃ j, P j := ⟨i, t + 1, le_rfl, hi⟩
  let j := Nat.find hP
  obtain ⟨v, hv, hvj⟩ := Nat.find_spec hP
  have hmin : ∀ u ≥ t + 1, ∀ l, InLabel (trees a x u).1 (p ++ [l]) (ss u) → j ≤ l :=
    fun u hu l hl => Nat.find_min' hP (show P l from ⟨u, hu, hl⟩)
  have hstep : ∀ u ≥ v, InLabel (trees a x u).1 (p ++ [j]) (ss u) →
      InLabel (trees a x (u + 1)).1 (p ++ [j]) (ss (u + 1)) ∧
        Stable (rawAt a x u) (p ++ [j]) := by
    intro u hu huj
    obtain ⟨l, hle, hl, hsame⟩ := label_child_after_step hr (hT u (by omega)).2
      (hU u (by omega)) (hT (u + 1) (by omega)).1 huj
    have he : l = j := le_antisymm hle (hmin (u + 1) (by omega) l hl)
    exact ⟨he ▸ hl, hsame he⟩
  refine ⟨j, v, fun u hu => ?_⟩
  have hstay : ∀ u ≥ v, InLabel (trees a x u).1 (p ++ [j]) (ss u) := by
    intro u hu
    induction hu with
    | refl => exact hvj
    | step hu ih => exact (hstep _ hu ih).1
  exact ⟨hstay u hu, (hstep u hu (hstay u hu)).2⟩

private theorem accepting_branch {n k : ℕ} {a : Buchi (Fin n) (Fin k)}
    {x : ωSequence (Fin k)} {ss : ωSequence (Fin n)}
    (hr : a.Run x ss) (ha : ∃ᶠ t in atTop, ss t ∈ a.accept) :
    ∃ p, Covers a x ss p ∧ ∃ᶠ t in atTop, Green (rawAt a x t) p := by
  classical
  let P (l : ℕ) := ∃ p : Address, p.length = l ∧ Covers a x ss p
  have hzero : P 0 := ⟨[], rfl, covers_root hr⟩
  obtain ⟨p, hlen, hc⟩ := Nat.findGreatest_spec (P := P) (n := n) (Nat.zero_le n) hzero
  refine ⟨p, hc, ?_⟩
  by_contra hng
  obtain ⟨j, U, hU⟩ := covers_child hr ha hc hng
  have hn : Node (trees a x U).1 (p ++ [j]) := Or.inr ⟨ss U, (hU U le_rfl).1⟩
  have hbound := ((trees a x U).2.toShape.length_le_key hn).trans ((trees a x U).2.bounded hn)
  have hmax := Nat.le_findGreatest hbound (show P (p ++ [j]).length from
    ⟨p ++ [j], rfl, U, hU⟩)
  simp only [List.length_append, List.length_cons, List.length_nil] at hmax
  omega

private theorem accepting_colors {n k : ℕ} {a : Buchi (Fin n) (Fin k)} {x : ωSequence (Fin k)}
    (ha : x ∈ language a) : ωSequence.ParityEven (colors a x : ωSequence ℕ) := by
  obtain ⟨ss, hr, hfreq⟩ : ∃ ss, a.Run x ss ∧ ∃ᶠ t in atTop, ss t ∈ a.accept := ha
  obtain ⟨p, ⟨T, hT⟩, hg⟩ := accepting_branch hr hfreq
  have hb : key p ≤ n := (trees a x T).2.bounded (Or.inr ⟨ss T, (hT T le_rfl).1⟩)
  obtain ⟨v, -, hmax⟩ :=
    ωSequence.exists_isMaxInfOcc (ps := (colors a x : ωSequence ℕ)) (colors_bound a x)
  let c := 2 * (n + 1 - key p)
  have hlarge : ∃ᶠ t in atTop, c ≤ colors a x t := by
    apply frequently_atTop.mpr
    intro l
    obtain ⟨t, ht, hgreen⟩ := frequently_atTop.mp hg (max l T)
    have hp : Node (trees a x t).1 p := Or.inr ⟨ss t, (hT t (by omega)).1⟩
    exact ⟨t + 1, by omega, event_le_priority (Or.inr ⟨p, hp, Or.inl ⟨rfl, hgreen⟩⟩)⟩
  obtain ⟨_, hc, hv⟩ := (hlarge.and_eventually (hmax.eventually_le (colors_bound a x))).exists
  have hcv : c ≤ v := hc.trans hv
  obtain ⟨t, ht, he⟩ := frequently_atTop.mp hmax.1 (T + 1)
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  change stepPriority (trees a x u).1 (rawAt a x u) = v at he
  have hE := he ▸ priority_event (trees a x u).1 (rawAt a x u)
  refine ⟨v, ?_, hmax⟩
  rcases hE with he' | ⟨w, hw, ⟨he', -⟩ | ⟨he', hbad⟩⟩
  · dsimp [c] at hcv
    omega
  · exact ⟨n + 1 - key w, by omega⟩
  · have hbw := (trees a x u).2.bounded hw
    have hle : key w ≤ key p := by dsimp [c] at hcv; omega
    obtain ⟨hp, hs⟩ := hT u (by omega)
    exact (hbad (stable_older (Or.inr ⟨ss u, hp⟩) hw hs hle)).elim

private theorem even_event {n : ℕ} {f g : Owners n} {v : ℕ} (he : Event f g v) (hv : Even v) :
    ∃ p, Node f p ∧ v = 2 * (n + 1 - key p) ∧ Green g p := by
  obtain ⟨u, hu⟩ := hv
  rcases he with e | ⟨p, hp, ⟨e, hg⟩ | ⟨e, -⟩⟩
  · omega
  · exact ⟨p, hp, e, hg⟩
  · omega

private theorem recurring_green {n k : ℕ} {a : Buchi (Fin n) (Fin k)}
    {x : ωSequence (Fin k)} (h : ωSequence.ParityEven (colors a x : ωSequence ℕ)) :
    ∃ p T, (∀ t ≥ T, Node (trees a x t).1 p ∧ Stable (rawAt a x t) p) ∧
      ∃ᶠ t in atTop, Green (rawAt a x t) p := by
  obtain ⟨v, hev, hmax⟩ := h
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hmax.eventually_le (colors_bound a x))
  obtain ⟨l, hl, hvl⟩ := frequently_atTop.mp hmax.1 (T + 1)
  obtain ⟨t, rfl⟩ : ∃ t, l = t + 1 := ⟨l - 1, by omega⟩
  change stepPriority (trees a x t).1 (rawAt a x t) = v at hvl
  obtain ⟨p, hp, hv, -⟩ := even_event (hvl ▸ priority_event (trees a x t).1 (rawAt a x t)) hev
  have hstable : ∀ u ≥ t, Node (trees a x u).1 p → Stable (rawAt a x u) p := by
    intro u hu hpu
    by_contra hb
    have hbound : colors a x (u + 1) ≤ v := hT (u + 1) (by omega)
    have hbad : 2 * (n + 1 - key p) + 1 ≤ colors a x (u + 1) :=
      event_le_priority (Or.inr ⟨p, hpu, Or.inr ⟨rfl, hb⟩⟩)
    omega
  have hnode : ∀ u ≥ t, Node (trees a x u).1 p := by
    intro u hu
    induction hu with
    | refl => exact hp
    | step hu ih => exact stable_node (hstable _ hu ih)
  refine ⟨p, t, fun u hu => ⟨hnode u hu, hstable u hu (hnode u hu)⟩, ?_⟩
  apply frequently_atTop.mpr
  intro m
  obtain ⟨j, hj, hve⟩ := frequently_atTop.mp hmax.1 (max t m + 1)
  obtain ⟨u, rfl⟩ : ∃ u, j = u + 1 := ⟨j - 1, by omega⟩
  change stepPriority (trees a x u).1 (rawAt a x u) = v at hve
  obtain ⟨w, hw, he, hg⟩ := even_event (hve ▸ priority_event (trees a x u).1 (rawAt a x u)) hev
  have hpu := hnode u (by omega)
  have hbp := (trees a x u).2.bounded hpu
  have hbw := (trees a x u).2.bounded hw
  have hw' : w = p := (trees a x u).2.unique hw hpu (by omega)
  exact ⟨u, by omega, hw' ▸ hg⟩

/-- Keep only the Büchi transitions that attained the selected address. -/
private def Chosen {n k : ℕ} (a : Buchi (Fin n) (Fin k)) (x : ωSequence (Fin k))
    (t : ℕ) (q r : Fin n) : Prop :=
  ∃ w, candidate a (trees a x t).1 (x t) q r = some w ∧ rawAt a x t r = some w

private theorem chosen_prev {n k : ℕ} {a : Buchi (Fin n) (Fin k)} {x : ωSequence (Fin k)}
    {t : ℕ} {r : Fin n} {p : Address} (hs : Stable (rawAt a x t) p) (hb : key p ≤ n)
    (hr : InLabel (trees a x (t + 1)).1 p r) :
    ∃ q, InLabel (trees a x t).1 p q ∧ Chosen a x t q r := by
  obtain ⟨w, hw, hcut⟩ := (stable_label hs).mp hr
  obtain ⟨q, hq⟩ := (selected_spec hw).1
  obtain ⟨u, hu, -, he⟩ := candidate_eq_some.mp hq
  have hp : p <+: extendCandidate a r u := he ▸ hcut.trans cut_spec.1
  exact ⟨q, ⟨u, hu, prefix_candidate hb hp⟩, w, hq, hw⟩

private theorem label_root {n : ℕ} {f : Owners n} {p : Address} {q : Fin n}
    (hp : InLabel f p q) : InLabel f [] q := by
  obtain ⟨w, hw, -⟩ := hp
  exact ⟨w, hw, List.nil_prefix⟩

/-- A graph with finite layers, predecessors and arbitrarily late vertices has an infinite
path. -/
private theorem infinite_path {α : Type*} [Finite α]
    (V : ℕ → α → Prop) (E : ℕ → α → α → Prop)
    (hprev : ∀ t r, V (t + 1) r → ∃ q, V t q ∧ E t q r)
    (hlarge : ∃ᶠ t in atTop, ∃ q, V t q) :
    ∃ s : ℕ → α, (∀ t, V t (s t)) ∧ ∀ t, E t (s t) (s (t + 1)) := by
  classical
  let Prefix (t : ℕ) (s : ℕ → α) :=
    (∀ u ≤ t, V u (s u)) ∧ ∀ u < t, E u (s u) (s (u + 1))
  have hprefix : ∀ t q, V t q → ∃ s, s t = q ∧ Prefix t s := by
    intro t
    induction t with
    | zero =>
      intro q hq
      exact ⟨fun _ => q, rfl, fun u hu => (Nat.le_zero.mp hu).symm ▸ hq,
        fun u hu => (Nat.not_lt_zero u hu).elim⟩
    | succ t ih =>
      intro r hr
      obtain ⟨q, hq, hE⟩ := hprev t r hr
      obtain ⟨s, hs, hV, hEs⟩ := ih q hq
      let s' (u : ℕ) := if u ≤ t then s u else r
      refine ⟨s', by simp [s'], ?_, ?_⟩
      · intro u hu
        by_cases h : u ≤ t
        · simpa [s', h] using hV u h
        · have he : u = t + 1 := by omega
          subst u
          simpa [s'] using hr
      · intro u hu
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hlt | rfl
        · simpa [s', hlt.le, Nat.succ_le_of_lt hlt] using hEs u hlt
        · simpa [s', hs] using hE
  let Live (t : ℕ) (q : α) := ∃ᶠ j in atTop, ∃ s, s t = q ∧ Prefix j s
  have hstart : ∃ q, Live 0 q := by
    have hex : ∃ᶠ j in atTop, ∃ q ∈ (Set.univ : Set α), ∃ s, s 0 = q ∧ Prefix j s :=
      hlarge.mono fun j ⟨r, hr⟩ =>
        let ⟨s, _, hs⟩ := hprefix j r hr
        ⟨s 0, Set.mem_univ _, s, rfl, hs⟩
    obtain ⟨q, -, hq⟩ := Set.finite_univ.frequently_exists.mp hex
    exact ⟨q, hq⟩
  have hextend : ∀ t q, Live t q → ∃ r, Live (t + 1) r ∧ E t q r := by
    intro t q hq
    have hex : ∃ᶠ j in atTop, ∃ r ∈ (Set.univ : Set α),
        E t q r ∧ ∃ s, s (t + 1) = r ∧ Prefix j s := by
      refine (hq.and_eventually (eventually_ge_atTop (t + 1))).mono ?_
      rintro j ⟨⟨s, hs, hp⟩, hj⟩
      exact ⟨s (t + 1), Set.mem_univ _, hs ▸ hp.2 t (by omega), s, rfl, hp⟩
    obtain ⟨r, -, hr⟩ := Set.finite_univ.frequently_exists.mp hex
    obtain ⟨_, he, -⟩ := hr.exists
    exact ⟨r, hr.mono fun _ hh => hh.2, he⟩
  obtain ⟨q, hq⟩ := hstart
  let s : (t : ℕ) → {r // Live t r} := Nat.rec ⟨q, hq⟩ fun t r =>
    ⟨(hextend t r.1 r.2).choose, (hextend t r.1 r.2).choose_spec.1⟩
  refine ⟨fun t => (s t).1, fun t => ?_, fun t => (hextend t (s t).1 (s t).2).choose_spec.2⟩
  obtain ⟨j, hj, u, hu, hp⟩ := frequently_atTop.mp (s t).2 t
  change V t (s t).1
  rw [← hu]
  exact hp.1 t hj

private theorem chosen_unextended {n k : ℕ} {a : Buchi (Fin n) (Fin k)}
    {x : ωSequence (Fin k)} {t : ℕ} {q r : Fin n} {p : Address}
    (he : Chosen a x t q r) (hq : (trees a x t).1 q = some p) (hr : r ∉ a.accept) :
    rawAt a x t r = some p := by
  classical
  obtain ⟨w, hc, hw⟩ := he
  obtain ⟨u, hu, -, hwu⟩ := candidate_eq_some.mp hc
  have hp : u = p := Option.some.inj (hu.symm.trans hq)
  simpa only [hwu, hp, extendCandidate, ite_eq_right hr] using hw

private theorem chosen_accepting {n k : ℕ} {a : Buchi (Fin n) (Fin k)}
    {x : ωSequence (Fin k)} {p : Address} {T : ℕ} {s : ℕ → Fin n}
    (hstable : ∀ t ≥ T, Stable (rawAt a x t) p)
    (hg : ∃ᶠ t in atTop, Green (rawAt a x t) p)
    (hlabel : ∀ t ≥ T, InLabel (trees a x t).1 p (s t))
    (he : ∀ t, Chosen a x t (s t) (s (t + 1))) :
    ∃ᶠ t in atTop, s t ∈ a.accept := by
  by_contra hfreq
  obtain ⟨U, hU⟩ := eventually_atTop.mp (not_frequently.mp hfreq)
  obtain ⟨l, hl, hgl⟩ := frequently_atTop.mp hg (max U T)
  have hsl := hstable l (by omega)
  obtain ⟨w, hw, hcut⟩ := (stable_label hsl).mp (hlabel (l + 1) (by omega))
  have hstart : (trees a x (l + 1)).1 (s (l + 1)) = some p :=
    stable_owner hsl hw (green_cut hgl hcut)
  have hstay : ∀ u ≥ l + 1, (trees a x u).1 (s u) = some p := by
    intro u hu
    induction hu with
    | refl => exact hstart
    | @step u hu ih =>
      have hs := hstable u ((show T ≤ l + 1 by omega).trans hu)
      have hn := (show U ≤ l + 1 by omega).trans (Nat.le_trans hu (Nat.le_succ u))
      have hsel := chosen_unextended (he u) ih (hU (u + 1) hn)
      have hp : cut (rawAt a x u) p = p :=
        prefix_eq cut_spec.1 (cut_extends (List.prefix_refl _) fun _ hv hne =>
          retained_ancestors_owned hs.1 hv hne)
      exact stable_owner hs hsel hp
  obtain ⟨u, hu, hgu⟩ := frequently_atTop.mp hg (l + 1)
  exact hgu.2.1 _ (chosen_unextended (he u) (hstay u hu) (hU _ (by omega)))

private theorem colors_accepting {n k : ℕ} {a : Buchi (Fin n) (Fin k)}
    {x : ωSequence (Fin k)} (h : ωSequence.ParityEven (colors a x : ωSequence ℕ)) :
    x ∈ language a := by
  obtain ⟨p, T, hstable, hg⟩ := recurring_green h
  let V (t : ℕ) (q : Fin n) := InLabel (trees a x t).1 (if T ≤ t then p else []) q
  have hprev : ∀ t r, V (t + 1) r → ∃ q, V t q ∧ Chosen a x t q r := by
    intro t r hr
    by_cases ht : T ≤ t
    · have hts : T ≤ t + 1 := by omega
      have hp : InLabel (trees a x (t + 1)).1 p r := by simpa only [V, ite_eq_left hts] using hr
      simpa only [V, ite_eq_left ht] using
        chosen_prev (hstable t ht).2 ((trees a x t).2.bounded (hstable t ht).1) hp
    · have hp : InLabel (trees a x (t + 1)).1 [] r := label_root hr
      simpa only [V, ite_eq_right ht] using chosen_prev (root_stable _) (by simp) hp
  have hlarge : ∃ᶠ t in atTop, ∃ q, V t q := by
    apply frequently_atTop.mpr
    intro m
    obtain ⟨u, hu, hgu⟩ := frequently_atTop.mp hg (max T m)
    have hs := (hstable u (by omega)).2
    obtain ⟨q, hq⟩ := green_has_owner hgu
    have hl : InLabel (trees a x (u + 1)).1 p q := by
      have hh := (compact_label (q := q) hs.1).mpr ⟨p, hq, List.prefix_refl _⟩
      have hm : p.map (rank (retained (rawAt a x u))) = p :=
        stable_map (selected_shape a (trees a x u) (x u)) hs
      rwa [hm] at hh
    exact ⟨u + 1, by omega, q, by simpa only [V, ite_eq_left (show T ≤ u + 1 by omega)] using hl⟩
  obtain ⟨s, hV, hE⟩ := infinite_path V (Chosen a x) hprev hlarge
  change ∃ ss : ωSequence (Fin n), a.Run x ss ∧ ∃ᶠ t in atTop, ss t ∈ a.accept
  refine ⟨s, ⟨start_label.mp (label_root (hV 0)), fun t => ?_⟩, ?_⟩
  · obtain ⟨_, hc, _⟩ := hE t
    obtain ⟨_, _, ht, _⟩ := candidate_eq_some.mp hc
    exact ht
  · exact chosen_accepting (s := s) (fun t ht => (hstable t ht).2) hg
      (fun t ht => by simpa only [V, ite_eq_left ht] using hV t) hE

/-! ## Finite encoding and state bound -/

private noncomputable def nodeAt {n : ℕ} (f : Tree n) (i : ℕ) : Address := by
  classical
  exact if h : ∃ p, Node f.1 p ∧ key p = i then h.choose else []

private theorem nodeAt_node {n : ℕ} (f : Tree n) (i : ℕ) : Node f.1 (nodeAt f i) := by
  classical
  unfold nodeAt
  split
  · rename_i h
    exact h.choose_spec.1
  · exact Or.inl rfl

private theorem nodeAt_eq {n : ℕ} (f : Tree n) {p : Address} (hp : Node f.1 p) {i : ℕ}
    (hi : key p = i) : nodeAt f i = p := by
  classical
  unfold nodeAt
  split
  · rename_i h
    exact f.2.unique h.choose_spec.1 hp (h.choose_spec.2.trans hi.symm)
  · rename_i h
    exact (h ⟨p, hp, hi⟩).elim

private noncomputable def parentCode {n : ℕ} (f : Tree n) (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨key (nodeAt f i).dropLast, Nat.lt_succ_iff.mpr
    (f.2.bounded ((nodeAt_node f i).prefix (List.dropLast_prefix _)))⟩

private theorem parentCode_snoc {n : ℕ} (f : Tree n) {p : Address} {j : ℕ}
    (hp : Node f.1 (p ++ [j])) (i : Fin (n + 1)) (hi : i.val = j) :
    (parentCode f i).val = key p := by
  change key (nodeAt f i).dropLast = key p
  rw [nodeAt_eq f hp (by simpa using hi.symm)]
  simp

private def ownerCode {n : ℕ} (f : Tree n) (q : Fin n) : Option (Fin (n + 1)) :=
  (f.1 q).pmap (p := fun p => key p ≤ n) (fun p hp => ⟨key p, Nat.lt_succ_iff.mpr hp⟩)
    (fun _ h => f.2.bounded (Node.of_owner h))

private abbrev TreeCode (n : ℕ) :=
  (Fin (n + 1) → Fin (n + 1)) × (Fin n → Option (Fin (n + 1)))

/-- Parent names and owner names determine all addresses in the tree. -/
private noncomputable def treeCode {n : ℕ} (f : Tree n) : TreeCode n :=
  (parentCode f, ownerCode f)

private theorem treeCode_injective {n : ℕ} : Function.Injective (treeCode (n := n)) := by
  intro f g he
  have hparent : parentCode f = parentCode g := congrArg Prod.fst he
  have howner : ownerCode f = ownerCode g := congrArg Prod.snd he
  have hpath : ∀ j p w, Node f.1 p → Node g.1 w → key p = j → key w = j → p = w := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro p w hp hw hj hk
      by_cases hzero : j = 0
      · have pnil : p = [] := f.2.unique hp (Or.inl rfl) (hj.trans hzero)
        have wnil : w = [] := g.2.unique hw (Or.inl rfl) (hk.trans hzero)
        exact pnil.trans wnil.symm
      obtain ⟨u, i, rfl⟩ := (snoc_cases p).resolve_left (by
        rintro rfl
        exact hzero hj.symm)
      obtain ⟨v, l, rfl⟩ := (snoc_cases w).resolve_left (by
        rintro rfl
        exact hzero hk.symm)
      have hi : i = j := (key_snoc _ _).symm.trans hj
      have hl : l = j := (key_snoc _ _).symm.trans hk
      subst i
      subst l
      let b : Fin (n + 1) := ⟨j, Nat.lt_succ_iff.mpr (hj ▸ f.2.bounded hp)⟩
      have hle : key u < j := f.2.increasing _ _ hp
      have hkeys : key u = key v := by
        rw [← parentCode_snoc f hp b rfl, ← parentCode_snoc g hw b rfl, hparent]
      have huv := ih (key u) hle u v (hp.prefix (List.prefix_append _ _))
        (hw.prefix (List.prefix_append _ _)) rfl hkeys.symm
      rw [huv]
  apply Subtype.ext
  funext q
  have hq : (f.1 q).map key = (g.1 q).map key := by
    simpa only [ownerCode, Option.map_pmap, Option.pmap_eq_map] using
      congrArg (Option.map Fin.val) (congrFun howner q)
  cases hf : f.1 q with
  | none =>
    cases hg : g.1 q with
    | none => rfl
    | some w => simp [hf, hg] at hq
  | some p =>
    cases hg : g.1 q with
    | none => simp [hf, hg] at hq
    | some w =>
      have hkeys : key p = key w := by simpa [hf, hg] using hq
      rw [hpath (key p) p w (Node.of_owner hf) (Node.of_owner hg) rfl hkeys.symm]

private noncomputable local instance (n : ℕ) : Fintype (Tree n) :=
  Fintype.ofInjective treeCode treeCode_injective

private abbrev Priority (n : ℕ) := Fin (2 * (n + 1) + 2)

private theorem card_tree (n : ℕ) :
    Fintype.card (Tree n) ≤ (n + 1) ^ (n + 1) * (n + 2) ^ n := by
  calc
    Fintype.card (Tree n) ≤ Fintype.card (TreeCode n) :=
      Fintype.card_le_of_injective treeCode treeCode_injective
    _ = _ := by simp [TreeCode, Fintype.card_prod, Fintype.card_option]

private theorem card_machine {n : ℕ} (hn : 0 < n) :
    Fintype.card (Tree n × Priority n) ≤ 2 ^ (5 * n * (Nat.log2 (n + 1) + 1)) := by
  let L := Nat.log2 (n + 1) + 1
  let B := 2 ^ L
  have hb : n + 2 ≤ B := Nat.lt_log2_self (n := n + 1)
  have hb₂ : 2 ≤ B := by omega
  have hcolor : 2 * (n + 1) + 2 ≤ B ^ 2 := by
    rw [pow_two]
    calc
      2 * (n + 1) + 2 = 2 * (n + 2) := by omega
      _ ≤ B * B := Nat.mul_le_mul hb₂ hb
  have hcard : Fintype.card (Tree n × Priority n) ≤
      ((n + 1) ^ (n + 1) * (n + 2) ^ n) * (2 * (n + 1) + 2) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (card_tree n)
  calc
    Fintype.card (Tree n × Priority n)
        ≤ B ^ (n + 1) * B ^ n * B ^ 2 :=
      hcard.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_left hb _)) hcolor)
    _ = B ^ (n + 1 + n + 2) := by rw [pow_add B (n + 1 + n) 2, pow_add B (n + 1) n]
    _ ≤ 2 ^ (5 * n * L) := by
      dsimp only [B]
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      rw [Nat.mul_comm L]
      exact Nat.mul_le_mul_right L (by omega)

private noncomputable def machine {n k : ℕ} (a : Buchi (Fin n) (Fin k)) :
    DetParity (Tree n × Priority n) (Fin k) where
  start := (startTree a, ⟨1, by omega⟩)
  trans s b :=
    (nextTree a s.1 b, ⟨stepPriority s.1.1 (selected a s.1.1 b),
      Nat.lt_succ_iff.mpr (priority_bound _ _)⟩)
  priority s := s.2.val

private theorem machine_run {n k : ℕ} (a : Buchi (Fin n) (Fin k)) (x : ωSequence (Fin k))
    (t : ℕ) : ((machine a).run x t).1 = trees a x t ∧
      (machine a).priority ((machine a).run x t) = colors a x t := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    simp only [DetParity.run, machine, trees, colors, rawAt] at ih ⊢
    rw [ih.1]
    exact ⟨rfl, rfl⟩

private theorem machine_language {n k : ℕ} (a : Buchi (Fin n) (Fin k)) :
    (machine a).language = language a := by
  apply ωLanguage.mem_ext
  intro x
  have h : (((machine a).run x : ℕ → _) : ωSequence _).map (machine a).priority =
      (colors a x : ωSequence ℕ) := by
    apply ωSequence.ext
    intro t
    exact (machine_run a x t).2
  change ωSequence.ParityEven _ ↔ x ∈ language a
  rw [h]
  exact ⟨colors_accepting, accepting_colors⟩

private def relabel {S T A : Type*} (e : S ≃ T) (d : DetParity S A) : DetParity T A where
  start := e d.start
  trans s b := e (d.trans (e.symm s) b)
  priority s := d.priority (e.symm s)

private theorem relabel_language {S T A : Type*} (e : S ≃ T) (d : DetParity S A) :
    (relabel e d).language = d.language := by
  apply ωLanguage.mem_ext
  intro x
  have hr : ∀ t, (relabel e d).run x t = e (d.run x t) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change e (d.trans (e.symm ((relabel e d).run x t)) (x t)) = e (d.trans (d.run x t) (x t))
      rw [ih, Equiv.symm_apply_apply]
  have h : (((relabel e d).run x : ℕ → T) : ωSequence T).map (relabel e d).priority =
      ((d.run x : ℕ → S) : ωSequence S).map d.priority := by
    apply ωSequence.ext
    intro t
    change d.priority (e.symm ((relabel e d).run x t)) = d.priority (d.run x t)
    rw [hr, Equiv.symm_apply_apply]
  change ωSequence.ParityEven _ ↔ ωSequence.ParityEven _
  rw [h]

private theorem empty_language {k : ℕ} (a : Buchi (Fin 0) (Fin k)) :
    ∃ d : DetParity (Fin 1) (Fin k), d.language = language a := by
  let d : DetParity (Fin 1) (Fin k) := ⟨0, fun _ _ => 0, fun _ => 1⟩
  refine ⟨d, ωLanguage.mem_ext fun x => ?_⟩
  change ωSequence.ParityEven _ ↔
    ∃ ss : ωSequence (Fin 0), a.Run x ss ∧ ∃ᶠ t in atTop, ss t ∈ a.accept
  constructor
  · rintro ⟨v, hv, hm⟩
    obtain ⟨_, ht⟩ := hm.1.exists
    change 1 = v at ht
    exact (by decide : ¬ Even (1 : ℕ)) (ht.symm ▸ hv) |>.elim
  · rintro ⟨ss, -, -⟩
    exact (ss 0).elim0

/-- Source: S. Safra, "On the complexity of ω-automata", *Proceedings of FOCS
1988*, 319-327 (determinization to deterministic Rabin); N. Piterman, "From
nondeterministic Büchi and Streett automata to deterministic parity automata",
*Proceedings of LICS 2006*, 255-264, and "From nondeterministic Büchi and
Streett automata to deterministic parity automata", *Logical Methods in Computer
Science* 3 (2007) (deterministic parity automata with `2^O(n log n)`
states). -/
public theorem safra_piterman_wanted :
    ∃ c : ℕ, ∀ (n k : ℕ) (a : Buchi (Fin n) (Fin k)),
      ∃ m : ℕ, m ≤ 2 ^ (c * n * (Nat.log2 (n + 1) + 1)) ∧
        ∃ d : DetParity (Fin m) (Fin k), d.language = language a
    := by
  refine ⟨5, fun n k a => ?_⟩
  by_cases hn : n = 0
  · subst n
    exact ⟨1, by simp, empty_language a⟩
  let e := Fintype.equivFin (Tree n × Priority n)
  exact ⟨_, card_machine (Nat.pos_of_ne_zero hn), relabel e (machine a),
    (relabel_language e (machine a)).trans (machine_language a)⟩

end Cslib.SafraDeterminizationWanted
