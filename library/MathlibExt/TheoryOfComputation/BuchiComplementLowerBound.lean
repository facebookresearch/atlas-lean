/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Computability.Automata.NA.Basic
public import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Cslib.Computability.Automata.NA.BuchiEquiv
import Mathlib.Data.Fintype.Option
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Yan's lower bound for complementing Büchi automata

A seven-letter automaton encodes paths between tight rankings. An accepting visit forces the
rank to decrease. A run of the complement on a word cycling through the rankings therefore
needs a distinct recurrent state at each ranking. Counting the possible first two levels of a
ranking and applying Stirling's bound gives the lower bound of order `(0.76 n)^n`.

## Main results

* `Cslib.BuchiComplementLowerBoundWanted.yan_buchi_complement_lower_bound_wanted`

## Reference

Q. Yan, "Lower bounds for complementation of `ω`-automata via the full automata technique",
*Logical Methods in Computer Science* 4(1), 2008, arXiv:0802.1226.
-/

@[expose] public section

namespace Cslib.BuchiComplementLowerBoundWanted

open Cslib.Automata.NA Cslib.Automata.ωAcceptor Filter ωSequence

/-- Finite paths track whether an accepting state occurs before their last position. -/
private def path {α β : Type*} (ts : LTS α β) (F : Set α) : α → List β → α → Bool → Prop
  | p, [], q, h => p = q ∧ h = false
  | p, a :: w, q, h =>
    ∃ r b c, ts.Tr p a r ∧ path ts F r w q c ∧ (b = true ↔ p ∈ F) ∧ h = (b || c)

private theorem path_append {α β : Type*} {ts : LTS α β} {F : Set α}
    {p q : α} {u v : List β} {b : Bool} :
    path ts F p (u ++ v) q b ↔
      ∃ r h k, path ts F p u r h ∧ path ts F r v q k ∧ b = (h || k) := by
  induction u generalizing p b with
  | nil => cases b <;> simp [path]
  | cons a u ih =>
    simp only [List.cons_append, path, ih]
    constructor
    · rintro ⟨s, c, _, hs, ⟨r, h, k, hu, hv, rfl⟩, hc, rfl⟩
      exact ⟨r, c || h, k, ⟨s, c, h, hs, hu, hc, rfl⟩, hv, (Bool.or_assoc ..).symm⟩
    · rintro ⟨r, _, k, ⟨s, c, h, hs, hu, hc, rfl⟩, hv, rfl⟩
      exact ⟨s, c, h || k, hs, ⟨r, h, k, hu, hv, rfl⟩, hc, Bool.or_assoc ..⟩

private theorem path_execution {α β : Type*} {ts : LTS α β} {F : Set α}
    {p q : α} {w : List β} {b : Bool} :
    path ts F p w q b ↔ ∃ l, ts.Execution p w q l ∧
      (b = true ↔ ∃ s ∈ l.take w.length, s ∈ F) := by
  induction w generalizing p b with
  | nil =>
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨[p], .refl _, by simp⟩
    · rintro ⟨l, he, hb⟩
      cases he
      exact ⟨rfl, by simpa using hb⟩
  | cons a w ih =>
    constructor
    · rintro ⟨r, c, d, h, ht, hc, rfl⟩
      obtain ⟨l, hl, hd⟩ := ih.mp ht
      exact ⟨p :: l, .stepL h hl, by simp [hc, hd]⟩
    · rintro ⟨l, he, hb⟩
      cases he with
      | @stepL _ _ _ _ _ l h he =>
        classical
        refine ⟨_, decide (p ∈ F), decide (∃ s ∈ l.take w.length, s ∈ F), h, ih.mpr ⟨_, he, ?_⟩,
          by simp, ?_⟩
        · simp
        · apply Bool.eq_iff_iff.mpr
          simpa using hb

private theorem extract_path {α β : Type*} (a : Buchi α β) {s : ωSequence α}
    {w : ωSequence β} (h : a.toLTS.OmegaExecution s w) {i j : ℕ} (hij : i ≤ j) :
    ∃ b, path a.toLTS a.accept (s i) (w.extract i j) (s j) b ∧
      (b = true ↔ ∃ t, i ≤ t ∧ t < j ∧ s t ∈ a.accept) := by
  classical
  let P := ∃ t, i ≤ t ∧ t < j ∧ s t ∈ a.accept
  refine ⟨decide P, path_execution.mpr ⟨_, h.extract_execution hij, ?_⟩, by simp [P]⟩
  have htake : (s.extract i (j + 1)).take (w.extract i j).length = s.extract i j := by
    rw [length_extract, take_extract (by omega)]
    congr
    omega
  rw [htake, decide_eq_true_eq]
  constructor
  · rintro ⟨t, hit, hj', ht⟩
    have hk : t - i < j - i := by omega
    refine ⟨_, List.getElem_mem (by simpa [length_extract] using hk), ?_⟩
    simpa [get_extract hk, Nat.add_sub_of_le hit] using ht
  · rintro ⟨q, hq, hF⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
    rw [length_extract] at hk
    exact ⟨i + k, by omega, by omega, by simpa [get_extract hk] using hF⟩

private abbrev Reg (d : ℕ) := Fin (d + 2)

/-- Ordinary states carry ranks. The extra state records an accepting visit on a marked edge. -/
private def witness (d : ℕ) : Buchi (Option (Reg d)) (Fin 7) where
  start := {q | q.isSome}
  accept := {none}
  Tr p a q :=
    match a.val, p, q with
    | 0, some x, some y => y = finRotate (d + 2) x
    | 1, some x, some y => y = Equiv.swap 0 1 x
    | 2, some x, some y => x = y ∨ (x = 0 ∧ y = 1)
    | 3, some x, some y => x = y
    | 3, some x, none => x = 0
    | 4, none, some y => y = 1
    | 4, some x, some y => x = y
    | 5, some x, some y => x = y ∧ x ≠ 0
    | 6, some x, some y => x = y
    | _, _, _ => False

private abbrev Rel (d : ℕ) := Reg d → Reg d → Bool → Prop

private def comp {d : ℕ} (R S : Rel d) : Rel d :=
  fun p q b => ∃ r h k, R p r h ∧ S r q k ∧ b = (h || k)

private def realizes {d : ℕ} (w : List (Fin 7)) (R : Rel d) : Prop :=
  ∀ p t b, path (witness d).toLTS (witness d).accept (some p) w t b ↔
    ∃ q, t = some q ∧ R p q b

/-- Words for both orientations allow a letter sequence to be used in either direction. -/
private def encodable {d : ℕ} (R : Rel d) : Prop :=
  (∃ w, realizes w R) ∧ (∃ w, realizes w (fun p q b => R q p b))

private theorem realizes_append {d : ℕ} {R S : Rel d} {u v : List (Fin 7)}
    (hu : realizes u R) (hv : realizes v S) : realizes (u ++ v) (comp R S) := by
  intro p t b
  rw [path_append]
  constructor
  · rintro ⟨s, h, k, hs, ht, rfl⟩
    obtain ⟨r, rfl, hr⟩ := (hu ..).mp hs
    obtain ⟨q, rfl, hq⟩ := (hv ..).mp ht
    exact ⟨q, rfl, r, h, k, hr, hq, rfl⟩
  · rintro ⟨q, rfl, r, h, k, hr, hq, rfl⟩
    exact ⟨some r, h, k, (hu ..).mpr ⟨r, rfl, hr⟩, (hv ..).mpr ⟨q, rfl, hq⟩, rfl⟩

private theorem encodable_comp {d : ℕ} {R S : Rel d}
    (hR : encodable R) (hS : encodable S) : encodable (comp R S) := by
  obtain ⟨⟨u, hu⟩, ⟨u', hu'⟩⟩ := hR
  obtain ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩ := hS
  refine ⟨⟨u ++ v, realizes_append hu hv⟩, ⟨v' ++ u', ?_⟩⟩
  intro p t b
  rw [realizes_append hv' hu' p t b]
  simp only [comp]
  grind only [Bool.or_comm]

private def permRel {d : ℕ} (e : Equiv.Perm (Reg d)) : Rel d :=
  fun p q b => q = e p ∧ b = false

private theorem perm_word {d : ℕ} (e : Equiv.Perm (Reg d)) :
    ∃ w, realizes w (permRel e) := by
  classical
  let M : Submonoid (Equiv.Perm (Reg d)) :=
    { carrier := {e | ∃ w, realizes w (permRel e)}
      one_mem' := ⟨[], by simp [realizes, path, permRel, eq_comm]⟩
      mul_mem' := by
        rintro e f ⟨u, hu⟩ ⟨v, hv⟩
        refine ⟨v ++ u, ?_⟩
        intro p t b
        rw [realizes_append hv hu p t b]
        simp [comp, permRel, Equiv.Perm.mul_apply] }
  let τ : Equiv.Perm (Reg d) := finRotate (d + 2)
  let σ : Equiv.Perm (Reg d) := Equiv.swap 0 1
  have hτ : τ ∈ M := ⟨[0], by
    intro p t b
    cases t <;> simp [path, permRel, witness, τ]⟩
  have hσ : σ ∈ M := ⟨[1], by
    intro p t b
    cases t <;> simp [path, permRel, witness, σ]⟩
  let G : Subgroup (Equiv.Perm (Reg d)) :=
    { M with
      inv_mem' := fun {x} hx => by
        have he : x ^ (orderOf x - 1) = x⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          rw [← pow_succ, Nat.sub_one_add_one (orderOf_pos x).ne', pow_orderOf_eq_one]
        rw [← he]
        exact M.pow_mem hx _ }
  have hG : G = ⊤ := by
    rw [eq_top_iff, ← Equiv.Perm.closure_cycle_adjacent_swap
      (isCycle_finRotate (n := d)) support_finRotate (0 : Reg d)]
    rw [Subgroup.closure_le]
    simpa [finRotate_apply_zero, τ, σ] using
      (Set.insert_subset_iff.mpr ⟨hτ, Set.singleton_subset_iff.mpr hσ⟩ :
        ({τ, σ} : Set _) ⊆ G)
  have he : e ∈ G := hG ▸ Subgroup.mem_top e
  exact he

private theorem encodable_perm {d : ℕ} (e : Equiv.Perm (Reg d)) :
    encodable (permRel e) := by
  refine ⟨perm_word e, ?_⟩
  obtain ⟨w, hw⟩ := perm_word e.symm
  exact ⟨w, fun p t b => by
    rw [hw]
    simp only [permRel, Equiv.eq_symm_apply]
    grind⟩

private def edge {d : ℕ} (p q : Reg d) (b : Bool) : Rel d :=
  fun x y h => (x = y ∧ h = false) ∨ (x = p ∧ y = q ∧ h = b)

private def remove {d : ℕ} (p : Reg d) : Rel d :=
  fun x y h => x = y ∧ x ≠ p ∧ h = false

private theorem edge_word {d : ℕ} (b : Bool) :
    ∃ w, realizes w (edge (0 : Reg d) 1 b) := by
  cases b
  · refine ⟨[2], fun p t b => ?_⟩
    cases t <;> simp [path, witness, edge, or_and_right, and_assoc]
  · refine ⟨[3, 4], fun p t b => ?_⟩
    cases t <;> simp [path, witness, edge, Option.exists, and_assoc]
    grind

private theorem encodable_edge {d : ℕ} {p q : Reg d} (hpq : p ≠ q) (b : Bool) :
    encodable (edge p q b) := by
  classical
  have aux (x y : Reg d) (hxy : x ≠ y) : ∃ w, realizes w (edge x y b) := by
    let s := Equiv.swap x 0
    let t := Equiv.swap (s y) 1
    let e := s.trans t
    have hx : e x = 0 := by
      have h0 : s y ≠ 0 := by
        intro h
        exact hxy (s.injective (by simpa [s] using h.symm))
      simp [e, s, t, Equiv.swap_apply_of_ne_of_ne, h0.symm]
    have hy : e y = 1 := by simp [e, t]
    obtain ⟨u, hu⟩ := perm_word e
    obtain ⟨v, hv⟩ := edge_word (d := d) b
    obtain ⟨w, hw⟩ := perm_word e.symm
    refine ⟨u ++ v ++ w, fun p t k => ?_⟩
    rw [realizes_append (realizes_append hu hv) hw p t k]
    cases t <;> cases b <;> cases k <;>
      simp [comp, permRel, edge, ← hx, ← hy, Equiv.eq_symm_apply]
    grind
  refine ⟨aux p q hpq, ?_⟩
  obtain ⟨w, hw⟩ := aux q p hpq.symm
  exact ⟨w, fun x y k => by rw [hw]; simp [edge, eq_comm, and_left_comm]⟩

private theorem encodable_remove {d : ℕ} (p : Reg d) : encodable (remove p) := by
  classical
  let e := Equiv.swap p 0
  have he : e p = 0 := Equiv.swap_apply_left _ _
  obtain ⟨u, hu⟩ := perm_word e
  obtain ⟨v, hv⟩ := perm_word e.symm
  have hw : realizes [5] (remove (0 : Reg d)) := by
    intro x t k
    cases t <;> simp [path, witness, remove, and_assoc]
  have huv : realizes (u ++ [5] ++ v) (remove p) := by
    intro x t k
    rw [realizes_append (realizes_append hu hw) hv x t k]
    simp [comp, permRel, remove, ← he, and_comm]
  exact ⟨⟨_, huv⟩, ⟨_, fun x t k => by simpa [remove, eq_comm] using huv x t k⟩⟩

private def graph {d : ℕ} (f : Reg d → Reg d) (c : Reg d → Bool) : Rel d :=
  fun p q b => q = f p ∧ b = c p

private theorem encodable_id {d : ℕ} : encodable (graph (d := d) id fun _ => false) :=
  encodable_perm 1

private theorem encodable_redirect {d : ℕ} {x y : Reg d} (hxy : x ≠ y) (c : Bool) :
    encodable (graph (fun p => if p = x then y else p) (fun p => if p = x then c else false)) := by
  have H := encodable_comp (encodable_edge hxy c) (encodable_remove x)
  convert H using 1
  funext p q b
  apply propext
  simp only [graph, comp, remove, edge]
  constructor
  · split_ifs with hp <;> rintro ⟨rfl, rfl⟩
    · exact ⟨q, b, false, Or.inr ⟨hp, rfl, rfl⟩, ⟨rfl, hxy.symm, rfl⟩, by simp⟩
    · exact ⟨q, false, false, Or.inl ⟨rfl, rfl⟩, ⟨rfl, hp, rfl⟩, rfl⟩
  · rintro ⟨r, u, v, hr, ⟨rfl, hn, rfl⟩, rfl⟩
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp_all

private theorem encodable_retraction {d : ℕ} (g : Reg d → Reg d) (c : Reg d → Bool)
    (hg : ∀ x, g (g x) = g x) (hc : ∀ x, c (g x) = false) :
    encodable (graph g c) := by
  classical
  suffices H : ∀ s : Finset (Reg d),
      encodable (graph (fun p => if p ∈ s then g p else p)
        (fun p => if p ∈ s then c p else false)) by
    simpa using H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, ite_false]; exact encodable_id
  | @insert x s hx ih =>
    by_cases h : x = g x
    · convert ih using 1
      have hcx : c x = false := h ▸ hc x
      funext p q b
      by_cases hp : p = x
      · subst p
        simp [graph, hx, ← h, hcx]
      · simp [graph, hp]
    · have H := encodable_comp ih (encodable_redirect h (c x))
      convert H using 1
      funext p q b
      apply propext
      simp only [graph, comp, Finset.mem_insert]
      have hnx (p) : g p ≠ x := fun hp => h (by rw [← hp, hg])
      by_cases hp : p = x <;> by_cases hs : p ∈ s <;> simp_all

private theorem encodable_map {d : ℕ} {J : Type*} [Finite J] (f : Reg d → J)
    (a r : J → Reg d) (ha : Function.Injective a) (hr : ∀ j, f (r j) = j)
    (c : Reg d → Bool) (hc : ∀ j, c (r j) = false) :
    encodable (graph (a ∘ f) c) := by
  classical
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair r a
    (Function.LeftInverse.injective hr) ha
  have H := encodable_comp
    (encodable_retraction (r ∘ f) c (fun x => by simp [hr]) (fun x => hc _))
    (encodable_perm e)
  convert H using 1
  funext p q b
  simp [comp, graph, permRel, he]
  tauto

private def desc {d : ℕ} : Rel d :=
  fun x y b => (y = x ∧ b = false) ∨ (y < x ∧ b = true)

private theorem encodable_desc {d : ℕ} : encodable (desc (d := d)) := by
  classical
  have aux (s : Finset (Reg d × Reg d)) : ∃ R : Rel d, encodable R ∧
      (∀ p, R p p false) ∧ (∀ p q b, R p q b → desc p q b) ∧
      ∀ p q, (p, q) ∈ s → q < p → R p q true := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨_, encodable_id, fun _ => ⟨rfl, rfl⟩, fun _ _ _ h => Or.inl h, by simp⟩
    | @insert z s hz ih =>
      obtain ⟨R, hR, hI, hD, hS⟩ := ih
      rcases z with ⟨x, y⟩
      by_cases h : y < x
      · refine ⟨_, encodable_comp hR (encodable_edge h.ne' true),
          fun p => ⟨p, false, false, hI p, Or.inl ⟨rfl, rfl⟩, rfl⟩, ?_, ?_⟩
        · rintro p q b ⟨r, c, e, hr, he, rfl⟩
          rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · simpa using hD _ _ _ hr
          · rcases hD _ _ _ hr with ⟨rfl, rfl⟩ | ⟨hlt, rfl⟩
            · exact Or.inr ⟨h, rfl⟩
            · exact Or.inr ⟨lt_trans h hlt, rfl⟩
        · intro p q hp hq
          rcases Finset.mem_insert.mp hp with he | hs
          · obtain rfl : p = x := congrArg Prod.fst he
            obtain rfl : q = y := congrArg Prod.snd he
            exact ⟨p, false, true, hI p, Or.inr ⟨rfl, rfl, rfl⟩, rfl⟩
          · exact ⟨q, true, false, hS _ _ hs hq, Or.inl ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨R, hR, hI, hD, by grind⟩
  obtain ⟨R, hR, hI, hD, hS⟩ := aux Finset.univ
  convert hR using 1
  funext p q b
  exact propext ⟨fun h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨hlt, rfl⟩
    · exact hI _
    · exact hS _ _ (Finset.mem_univ _) hlt, hD p q b⟩

/-- Every even level has a representative that can stay at its level across a block. -/
private structure Tight {d : ℕ} (h : ℕ) (f : Reg d → ℕ) : Prop where
  bound : ∀ p, f p ≤ 2 * h
  level : ∀ j ≤ h, ∃ p, f p = 2 * j

private def between {d : ℕ} (f g : Reg d → ℕ) : Rel d :=
  fun p q b => (f p = g q ∧ f p % 2 = 0 ∧ b = false) ∨ (g q < f p ∧ b = true)

private theorem between_comp {d h : ℕ} {f g k : Reg d → ℕ}
    (hg : Tight h g) (hk : Tight h k) : comp (between f g) (between g k) = between f k := by
  funext p q b
  apply propext
  constructor
  · rintro ⟨r, c, e, hr, hs, rfl⟩
    rcases hr with ⟨hr, hp, rfl⟩ | ⟨hr, rfl⟩ <;>
      rcases hs with ⟨hs, hq, rfl⟩ | ⟨hs, rfl⟩ <;> simp_all [between]
    omega
  · intro H
    have hq := hk.bound q
    obtain ⟨r, hr⟩ := hg.level ((k q + 1) / 2) (by omega)
    rcases H with ⟨he, hp, rfl⟩ | ⟨hlt, rfl⟩
    · exact ⟨r, false, false, Or.inl ⟨by omega, hp, rfl⟩,
          Or.inl ⟨by omega, by omega, rfl⟩, rfl⟩
    · by_cases he : g r = k q
      · exact ⟨r, true, false, Or.inr ⟨by omega, rfl⟩, Or.inl ⟨he, by omega, rfl⟩, rfl⟩
      · by_cases hh : f p = g r
        · exact ⟨r, false, true, Or.inl ⟨hh, by omega, rfl⟩, Or.inr ⟨by omega, rfl⟩, rfl⟩
        · exact ⟨r, true, true, Or.inr ⟨by omega, rfl⟩, Or.inr ⟨by omega, rfl⟩, rfl⟩

-- Round the source rank down and the destination rank up to an even level. Between the two
-- maps, descending edges realize every permitted strict drop. Letter 6 pads the block.
private theorem rank_word {d h : ℕ} (hh : h < d + 2) {f g : Reg d → ℕ}
    (hf : Tight h f) (hg : Tight h g) :
    ∃ w : List (Fin 7), 0 < w.length ∧ realizes w (between f g) := by
  classical
  let J := Fin (h + 1)
  let a (j : J) : Reg d := ⟨j, by have := j.isLt; omega⟩
  have ha : Function.Injective a := fun _ _ e => Fin.ext (congrArg (Fin.val : Reg d → ℕ) e)
  let lo (p : Reg d) : J := ⟨f p / 2, by have := hf.bound p; omega⟩
  let hi (p : Reg d) : J := ⟨(g p + 1) / 2, by have := hg.bound p; omega⟩
  choose r hr using fun j : J => hf.level j.val (by have := j.isLt; omega)
  choose s hs using fun j : J => hg.level j.val (by have := j.isLt; omega)
  have H := encodable_map lo a r ha (fun j => Fin.ext (by simp [lo, hr]))
    (fun x => decide (f x % 2 = 1)) (fun j => by simp [hr])
  have G := encodable_map hi a s ha (fun j => Fin.ext (by dsimp [hi]; rw [hs]; omega))
    (fun x => decide (g x % 2 = 1)) (fun j => by simp [hs])
  obtain ⟨u, hu⟩ := H.1
  obtain ⟨v, hv⟩ := (encodable_desc (d := d)).1
  obtain ⟨z, hz⟩ := G.2
  have hpad : realizes [6] (graph (d := d) id fun _ => false) := by
    intro p t b
    cases t <;> simp [path, witness, graph]
    grind
  refine ⟨[6] ++ u ++ v ++ z, by simp, ?_⟩
  have hword := realizes_append (realizes_append (realizes_append hpad hu) hv) hz
  intro p t b
  rw [hword]
  apply exists_congr
  intro q
  apply and_congr_right
  intro _
  simp only [comp, graph, id_eq, Function.comp_apply,
    exists_and_left]
  cases b <;> by_cases hf' : f p % 2 = 1 <;> by_cases hg' : g q % 2 = 1 <;>
    simp [hf', hg', desc, between, a, hi, lo, Fin.ext_iff, Fin.lt_def] <;> omega

private theorem path_lasso {α β : Type*} [Inhabited β] (a : Buchi α β)
    {s q : α} {u v : List β} {c : Bool} (hs : s ∈ a.start)
    (hu : path a.toLTS a.accept s u q c) (hv : path a.toLTS a.accept q v q true) :
    u ++ω (ωSequence.const v).flatten ∈ language a := by
  obtain ⟨_, heu, _⟩ := path_execution.mp hu
  obtain ⟨l, hel, hh⟩ := path_execution.mp hv
  obtain ⟨x, hx, hacc⟩ := hh.mp rfl
  rw [hel.length', ← List.dropLast_eq_take] at hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  let ls := ωSequence.const l.dropLast
  let instLocalAuto1 : Inhabited α := ⟨q⟩
  have hp (k : ℕ) : 0 < (ls k).length := (Nat.zero_le i).trans_lt hi
  have hw (k : ℕ) : 0 < (ωSequence.const v k).length := by
    simpa [ls, ωSequence.const, List.length_dropLast, hel.length] using hp k
  have he : a.OmegaExecution ls.flatten (ωSequence.const v).flatten :=
    LTS.OmegaExecution.flatten_execution' (ts := ωSequence.const q)
      (sls := ωSequence.const l) (fun _ => hel) hw
  have hzero : ls.flatten 0 = q := by
    have h := ls.flatten_get_add (n := 0) (k := 0) (hp 0) hp
    simpa [ls, ωSequence.const, hel.start] using h
  obtain ⟨t, ht, ht0, _, htd⟩ := he.append heu.to_mTr hzero
  refine ⟨t, ⟨ht0 ▸ hs, ht⟩, frequently_atTop.mpr fun n => ?_⟩
  let j := ls.cumLen n + i
  have hn : n ≤ ls.cumLen n := (cumLen_strictMono hp).id_le n
  refine ⟨j + u.length, by dsimp [j]; omega, ?_⟩
  change t.drop u.length j ∈ a.accept
  rw [htd, ls.flatten_get_add (n := n) (by exact hi) hp]
  exact hacc

private theorem rank_trace {d h : ℕ} (hh : h < d + 2)
    (F : ℕ → Reg d → ℕ) (H : ∀ i, Tight h (F i)) :
    ∃ (w : ωSequence (Fin 7)) (N : ℕ → ℕ), N 0 = 0 ∧ StrictMono N ∧
      ∀ i j, i < j → realizes (w.extract (N i) (N j)) (between (F i) (F j)) := by
  choose u hlen hu using fun i => rank_word hh (H i) (H (i + 1))
  let us : ωSequence (List (Fin 7)) := ⟨u⟩
  have hN := cumLen_strictMono (ls := us) hlen
  refine ⟨us.flatten, us.cumLen, rfl, hN, fun i j hij => ?_⟩
  induction j, hij using Nat.le_induction with
  | base => rw [extract_flatten hlen]; exact hu i
  | succ j hj ih =>
    rw [← append_extract_extract (hN.monotone (by omega : i ≤ j)) (hN.monotone j.le_succ),
      extract_flatten hlen, ← between_comp (f := F i) (H j) (H (j + 1))]
    exact realizes_append ih (hu j)

private theorem rank_trace_reject {d : ℕ} {F : ℕ → Reg d → ℕ} {w : ωSequence (Fin 7)}
    {N : ℕ → ℕ} (h0 : N 0 = 0) (hN : StrictMono N)
    (hw : ∀ i j, i < j → realizes (w.extract (N i) (N j)) (between (F i) (F j))) :
    w ∉ language (witness d) := by
  classical
  rintro ⟨ss, hr, ha⟩
  obtain ⟨p, hp⟩ : ∃ p, ss 0 = some p := by
    have hs := hr.start
    cases he : ss 0 <;> simp_all [witness]
  have hb (i : ℕ) : ∃ q, ss (N i) = some q := by
    rcases i with _ | i
    · simpa [h0] using ⟨p, hp⟩
    obtain ⟨b, h, _⟩ := extract_path _ hr.trans (hN.monotone (Nat.zero_le (i + 1)))
    rw [h0, hp] at h
    obtain ⟨q, hq, _⟩ := (hw 0 (i + 1) (by omega) p _ b).mp (by simpa [h0] using h)
    exact ⟨q, hq⟩
  choose r hr' using hb
  let val (i : ℕ) := F i (r i)
  have hex : ∃ v, ∃ i, val i = v := ⟨_, 0, rfl⟩
  obtain ⟨i, hi⟩ := Nat.find_spec hex
  obtain ⟨t, ht, hacc⟩ := frequently_atTop.mp ha (N i)
  let j := t + i + 1
  have hij : i < j := by dsimp [j]; omega
  have htj : t < N j := by have := hN.id_le j; dsimp [j] at *; omega
  obtain ⟨b, hh, hhit⟩ := extract_path _ hr.trans (hN.monotone hij.le)
  have he := hhit.mpr ⟨t, ht, htj, hacc⟩
  rw [hr' i, hr' j, he] at hh
  obtain ⟨q, heq, hq⟩ := (hw i j hij ..).mp hh
  obtain rfl : r j = q := Option.some.inj heq
  have hlt : val j < val i := by simpa [between, val] using hq
  have := Nat.find_min' hex (show ∃ k, val k = val j from ⟨j, rfl⟩)
  omega

-- If two unequal rankings shared a recurrent complement state, cutting at the two occurrences
-- would give a lasso accepted by both automata. The orientation uses a state of decreasing rank.
private theorem tight_lower_bound {d h K m : ℕ} (hh : h < d + 2)
    (f : Fin K → Reg d → ℕ) (hi : Function.Injective f) (hf : ∀ i, Tight h (f i))
    (b : Buchi (Fin m) (Fin 7)) (hb : language b = (language (witness d))ᶜ) : K ≤ m := by
  classical
  by_cases hk : K = 0
  · omega
  let F (n : ℕ) := f ⟨n % K, Nat.mod_lt _ (by omega)⟩
  have hF (i : Fin K) (t : ℕ) : F (t * K + i) = f i := by
    apply congrArg f
    apply Fin.ext
    simp [Nat.mod_eq_of_lt i.isLt]
  obtain ⟨w, N, h0, hN, hw⟩ := rank_trace hh F (fun i => hf _)
  have hno := rank_trace_reject h0 hN hw
  have hyes : w ∈ language b := hb ▸ hno
  obtain ⟨ss, hr, ha⟩ := hyes
  have hrec (i : Fin K) : ∃ q, ∃ᶠ t in atTop, ss (N (t * K + i)) = q := by
    let seq : ωSequence (Fin m) := ⟨fun t => ss (N (t * K + i))⟩
    have hAll : ∃ᶠ k in atTop, seq k ∈ Set.univ := Frequently.of_forall fun _ => Set.mem_univ _
    obtain ⟨q, _, hq⟩ := frequently_in_finite_type.mp hAll
    exact ⟨q, hq⟩
  choose q hq using hrec
  have mono (i j : Fin K) (e : q i = q j) (x : Reg d) : f i x ≤ f j x := by
    by_contra! hlt
    obtain ⟨t, ht, hq₁⟩ := frequently_atTop.mp (hq i) 1
    let I := t * K + i
    have hI : 0 < I := by dsimp [I]; have := Nat.mul_pos ht (Nat.pos_of_ne_zero hk); omega
    obtain ⟨l, hl, hacc⟩ := frequently_atTop.mp ha (N I)
    obtain ⟨u, hu, hq₂⟩ := frequently_atTop.mp (hq j) (l + 1)
    let J := u * K + j
    have hJ : l < N J := by
      have := hN.id_le J
      have := Nat.le_mul_of_pos_right u (Nat.pos_of_ne_zero hk)
      dsimp [J] at *
      omega
    have hij : I < J := hN.lt_iff_lt.mp (lt_of_le_of_lt hl hJ)
    obtain ⟨c, hpre, _⟩ := extract_path _ hr.trans (show N 0 ≤ N I from hN.monotone (by omega))
    obtain ⟨k, hloop, hhit⟩ := extract_path _ hr.trans (hN.monotone hij.le)
    have hstate : ss (N J) = ss (N I) := hq₂.trans (e.symm.trans hq₁.symm)
    rw [hhit.mpr ⟨l, hl, hJ, hacc⟩, hstate] at hloop
    have hbmem := path_lasso b (h0.symm ▸ hr.start) hpre hloop
    obtain ⟨s, hs : F 0 s = 2 * h⟩ := (hf _ : Tight h (F 0)).level h le_rfl
    have hstep : ∃ c, between (F 0) (F I) s x c := by
      have hx := (hf i).bound x
      change ∃ c, between (F 0) (F (t * K + i)) s x c
      rw [hF i t]
      by_cases he : f i x = 2 * h
      · exact ⟨false, Or.inl ⟨hs.trans he.symm, by rw [hs]; omega, rfl⟩⟩
      · exact ⟨true, Or.inr ⟨lt_of_lt_of_le (lt_of_le_of_ne hx he) hs.ge, rfl⟩⟩
    obtain ⟨c', hc'⟩ := hstep
    have hp := (hw 0 I hI s (some x) c').mpr ⟨x, rfl, hc'⟩
    have hl' := (hw I J hij x (some x) true).mpr ⟨x, rfl,
      Or.inr ⟨by simpa only [I, J, hF i t, hF j u] using hlt, rfl⟩⟩
    rw [hb] at hbmem
    exact hbmem (path_lasso _ (s := some s) (by rfl) hp hl')
  have hinj : Function.Injective q := fun i j e => hi <| funext fun x =>
    le_antisymm (mono i j e x) (mono j i e.symm x)
  simpa using Fintype.card_le_of_injective q hinj

private abbrev Layer (n h : ℕ) :=
  {f : Fin n → Fin (2 * n + 1) //
    (∀ x, 0 < (f x).val ∧ (f x).val ≤ 2 * h) ∧
    ∀ j < h, ∃ x, (f x).val = 2 * (j + 1)}

private abbrev Ranking (n : ℕ) := (h : Fin (n + 1)) × Layer n h.val

private abbrev value {n : ℕ} (r : Ranking n) (x : Fin n) : ℕ := (r.2.val x).val

private abbrev Mark {n : ℕ} (t : Finset (Fin n)) := ↥(t.powerset.erase ∅)

private noncomputable def rest {n : ℕ} (t : Finset (Fin n)) :
    {x : Fin n // x ∉ t} ≃ Fin (n - t.card) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl]
    simp)

private noncomputable def joinedValue {n : ℕ} (t : Finset (Fin n)) (u : Mark t)
    (r : Ranking (n - t.card)) (x : Fin n) : ℕ :=
  if hx : x ∈ t then (if x ∈ u.val then 2 else 1) else value r (rest t ⟨x, hx⟩) + 2

private theorem join_mem {n : ℕ} {t : Finset (Fin n)} (u : Mark t)
    (r : Ranking (n - t.card)) (x : Fin n) : joinedValue t u r x ≤ 2 ↔ x ∈ t := by
  by_cases hx : x ∈ t
  · by_cases hu : x ∈ u.val <;> simp [joinedValue, hx, hu]
  · have := (r.2.property.1 (rest t ⟨x, hx⟩)).1
    simp [joinedValue, hx, value] at *
    omega

private theorem join_mark {n : ℕ} {t : Finset (Fin n)} (u : Mark t)
    (r : Ranking (n - t.card)) (x : Fin n) : joinedValue t u r x = 2 ↔ x ∈ u.val := by
  have hu := Finset.mem_powerset.mp (Finset.mem_erase.mp u.property).2
  by_cases hx : x ∈ t
  · simp [joinedValue, hx]
  · have h := mt (join_mem u r x).mp hx
    exact iff_of_false (by omega) (fun h => hx (hu h))

private noncomputable def joinRank {n : ℕ} (t : Finset (Fin n)) (u : Mark t)
    (r : Ranking (n - t.card)) : Ranking n := by
  have hup := Finset.mem_erase.mp u.property
  let x := (Finset.nonempty_iff_ne_empty.mpr hup.1).choose
  have hx : x ∈ u.val := (Finset.nonempty_iff_ne_empty.mpr hup.1).choose_spec
  have hxt := Finset.mem_powerset.mp hup.2 hx
  have ht := Finset.card_pos.mpr (show t.Nonempty from ⟨x, hxt⟩)
  have htn : t.card ≤ n := by simpa using t.card_le_univ
  have hr := r.1.isLt
  have hv (z : Fin n) : 0 < joinedValue t u r z ∧ joinedValue t u r z ≤ 2 * (r.1.val + 1) := by
    by_cases hz : z ∈ t
    · simp [joinedValue, hz]; split <;> omega
    · have := r.2.property.1 (rest t ⟨z, hz⟩)
      simp [joinedValue, hz, value] at *
      omega
  refine ⟨⟨r.1.val + 1, by omega⟩,
    ⟨fun z => ⟨joinedValue t u r z, by have := hv z; omega⟩, hv, ?_⟩⟩
  intro j hj
  change j < r.1.val + 1 at hj
  cases j with
  | zero => exact ⟨x, (join_mark u r x).mpr hx⟩
  | succ j =>
    obtain ⟨p, hp⟩ := r.2.property.2 j (by omega)
    let z := (rest t).symm p
    refine ⟨z.val, ?_⟩
    change joinedValue t u r z.val = _
    simp [joinedValue, z.property, z, value, hp]
    omega

private abbrev Subsets (n : ℕ) (i : Fin 5) :=
  ↥((Finset.univ : Finset (Fin n)).powersetCard (i.val + 1))

private abbrev Choices (n : ℕ) :=
  (i : Fin 5) × (t : Subsets n i) × Mark t.val × Ranking (n - t.val.card)

private noncomputable def joinChoice {n : ℕ} (c : Choices n) : Ranking n :=
  joinRank c.2.1.val c.2.2.1 c.2.2.2

private theorem joinChoice_injective (n : ℕ) : Function.Injective (joinChoice (n := n)) := by
  rintro ⟨i, ⟨t, ht⟩, u, r⟩ ⟨i', ⟨t', ht'⟩, u', r'⟩ he
  have hv (x : Fin n) := congrArg (fun R : Ranking n => value R x) he
  change ∀ x, joinedValue t u r x = joinedValue t' u' r' x at hv
  have heT : t = t' := Finset.ext fun x => by rw [← join_mem u r, ← join_mem u' r', hv]
  subst t'
  obtain rfl : i = i' := Fin.ext (by
    have h := (Finset.mem_powersetCard.mp ht).2
    have h' := (Finset.mem_powersetCard.mp ht').2
    omega)
  obtain rfl : u = u' := Subtype.ext (Finset.ext fun x => by
    rw [← join_mark u r, ← join_mark u' r', hv])
  have hh := congrArg (fun R : Ranking n => R.1.val) he
  change r.1.val + 1 = r'.1.val + 1 at hh
  rcases r with ⟨h, f⟩
  rcases r' with ⟨h', f'⟩
  obtain rfl : h = h' := Fin.ext (Nat.add_right_cancel hh)
  obtain rfl : f = f' := Subtype.ext (funext fun x => Fin.ext (by
    have H := hv ((rest t).symm x).val
    simpa [joinedValue, ((rest t).symm x).property, value] using H))
  rfl

-- Choose up to five states for levels 1 and 2. A nonempty subset occupies level 2.
-- The remaining states carry a smaller ranking whose levels shift up by two.
private theorem count_recurrence (n : ℕ) :
    ∑ i : Fin 5, n.choose (i.val + 1) * (2 ^ (i.val + 1) - 1) *
      Nat.card (Ranking (n - (i.val + 1))) ≤ Nat.card (Ranking n) := by
  classical
  have H := Nat.card_le_card_of_injective _ (joinChoice_injective n)
  convert H using 1
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Nat.card_sigma]
  have aux (t : Subsets n i) : Nat.card (Mark t.val × Ranking (n - t.val.card)) =
      (2 ^ (i.val + 1) - 1) * Nat.card (Ranking (n - (i.val + 1))) := by
    have ht := (Finset.mem_powersetCard.mp t.property).2
    rw [Nat.card_prod]
    have he : (∅ : Finset (Fin n)) ∈ t.val.powerset := by simp
    rw [Nat.card_eq_fintype_card (α := Mark t.val), Fintype.card_coe,
      Finset.card_erase_of_mem he, Finset.card_powerset, ht]
  rw [Finset.sum_congr rfl (fun t _ => aux t), Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_assoc]
  rfl

private abbrev growth (n : ℕ) : ℝ := (n.factorial : ℝ) * (2.07 : ℝ) ^ n

private theorem ranking_pos (n : ℕ) : 0 < Nat.card (Ranking n) := by
  apply Nat.card_pos_iff.mpr
  refine ⟨?_, inferInstance⟩
  cases n with
  | zero => exact ⟨0, (fun x => Fin.elim0 x), (fun x => Fin.elim0 x), by simp⟩
  | succ n =>
    refine ⟨1, (fun _ => ⟨2, by omega⟩), (fun _ => ⟨by norm_num, by simp⟩), ?_⟩
    intro j hj
    have h : j = 0 := by simpa using hj
    exact ⟨0, by simp [h]⟩

private theorem growth_step (n k : ℕ) (hk : k ≤ n) :
    (n.choose k : ℝ) * growth (n - k) = growth n / (k.factorial * (2.07 : ℝ) ^ k) := by
  have hfac : (n.choose k : ℝ) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hpow : (2.07 : ℝ) ^ n = 2.07 ^ (n - k) * 2.07 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [eq_div_iff (by positivity)]
  dsimp [growth]
  rw [hpow, ← hfac]
  ring

-- The first five terms already give a growth factor exceeding 2.07 after dividing by n!.
private theorem count_growth (n : ℕ) : growth n ≤ 1000 * Nat.card (Ranking n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hpos : (1 : ℝ) ≤ Nat.card (Ranking n) := by exact_mod_cast ranking_pos n
    by_cases hn : n < 5
    · have hb : growth n ≤ 1000 := by
        interval_cases n <;> norm_num [growth, Nat.factorial]
      exact hb.trans (le_mul_of_one_le_right (by norm_num) hpos)
    let weight (k : ℕ) : ℝ := ((2 ^ k - 1 : ℕ) : ℝ) / (k.factorial * (2.07 : ℝ) ^ k)
    have hw : 1 ≤ ∑ i : Fin 5, weight (i.val + 1) := by
      norm_num [Fin.sum_univ_succ, weight, Nat.factorial]
    calc
      growth n ≤ (∑ i : Fin 5, weight (i.val + 1)) * growth n :=
        le_mul_of_one_le_left (by positivity) hw
      _ = ∑ i : Fin 5, (n.choose (i.val + 1) : ℝ) * (2 ^ (i.val + 1) - 1 : ℕ) *
            growth (n - (i.val + 1)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_right_comm, growth_step n _ (by have := i.isLt; omega)]
        dsimp [weight]
        ring
      _ ≤ ∑ i : Fin 5, (n.choose (i.val + 1) : ℝ) * (2 ^ (i.val + 1) - 1 : ℕ) *
            (1000 * Nat.card (Ranking (n - (i.val + 1)))) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (ih _ (by omega)) (by positivity)
      _ = 1000 * ((∑ i : Fin 5, n.choose (i.val + 1) * (2 ^ (i.val + 1) - 1) *
            Nat.card (Ranking (n - (i.val + 1))) : ℕ) : ℝ) := by
        push_cast
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ 1000 * Nat.card (Ranking n) := by
        exact_mod_cast Nat.mul_le_mul_left 1000 (count_recurrence n)

private theorem ranking_bound {d m : ℕ} (b : Buchi (Fin m) (Fin 7))
    (hb : language b = (language (witness d))ᶜ) :
    Nat.card (Ranking (d + 1)) ≤ (d + 2) * m := by
  classical
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : Fin (d + 2), m := by
      apply Finset.sum_le_sum
      intro h _
      let e := (Finite.equivFin (Layer (d + 1) h.val)).symm
      let f (i : Fin (Nat.card (Layer (d + 1) h.val))) : Reg d → ℕ :=
        Fin.cases 0 (fun x => ((e i).val x).val)
      apply tight_lower_bound h.isLt f _ _ b hb
      · intro i j he
        apply e.injective
        apply Subtype.ext
        funext x
        apply Fin.ext
        simpa [f] using congrFun he x.succ
      · intro i
        constructor
        · exact Fin.cases (by simp [f]) (fun x => by simpa [f] using ((e i).property.1 x).2)
        · intro j hj
          cases j with
          | zero => exact ⟨0, rfl⟩
          | succ j =>
            obtain ⟨x, hx⟩ := (e i).property.2 j (by omega)
            exact ⟨x.succ, by simpa [f] using hx⟩
    _ = _ := by simp

private noncomputable abbrev ratio : ℝ := 2.07 / (0.76 * Real.exp 1)

private theorem ratio_gt_one : 1 < ratio := by
  rw [ratio, one_lt_div (by positivity)]
  linarith [Real.exp_one_lt_d9]

private abbrev target (n : ℕ) : ℝ := (0.76 * (n : ℝ)) ^ n

private theorem target_mul_ratio (n : ℕ) (hn : 1 ≤ n) : target n * ratio ^ n ≤ growth n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1 ≤ Real.sqrt (2 * Real.pi * n) := by
    apply Real.one_le_sqrt.mpr
    nlinarith [Real.two_le_pi, mul_le_mul_of_nonneg_left hn' Real.pi_pos.le]
  have hfac := (le_mul_of_one_le_left (pow_nonneg (by positivity : 0 ≤ (n : ℝ) / Real.exp 1) n)
    hs).trans (Stirling.le_factorial_stirling n)
  calc
    target n * ratio ^ n = ((n : ℝ) / Real.exp 1 * 2.07) ^ n := by
      rw [target, ← mul_pow]
      congr 1
      dsimp [ratio]
      field_simp
    _ ≤ growth n := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hfac (by positivity)

private theorem growth_succ (n : ℕ) :
    growth (n + 1) = growth n * ((n + 1 : ℝ) * 2.07) := by
  simp only [growth, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

private theorem large_bound {d m : ℕ} (b : Buchi (Fin m) (Fin 7))
    (hb : language b = (language (witness d))ᶜ)
    (hpoly : ((d + 3 : ℕ) : ℝ) ^ 3 ≤ (1 / 5000 : ℝ) * ratio ^ (d + 3)) :
    target (d + 3) ≤ m := by
  let n := d + 3
  have hnm : (Nat.card (Ranking (d + 1)) : ℝ) ≤ (d + 2 : ℝ) * m := by
    exact_mod_cast ranking_bound b hb
  have hg : growth n ≤ (5000 * (n : ℝ) ^ 3) * m := by
    have hg₁ := (count_growth (d + 1)).trans (mul_le_mul_of_nonneg_left hnm (by norm_num))
    have hprod := mul_le_mul_of_nonneg_right hg₁
      (by positivity : 0 ≤ (((d : ℝ) + 2) * 2.07) * ((d + 3) * 2.07))
    change growth (d + 1 + 1 + 1) ≤ _
    rw [growth_succ (d + 1 + 1), growth_succ (d + 1)]
    dsimp [n]
    push_cast at *
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ d ^ (3 : ℕ)) (Nat.cast_nonneg (α := ℝ) m),
      mul_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2) (Nat.cast_nonneg (α := ℝ) m),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) m)]
  have hx : 5000 * (n : ℝ) ^ 3 ≤ ratio ^ n := by
    change (n : ℝ) ^ 3 ≤ (1 / 5000 : ℝ) * ratio ^ n at hpoly
    linarith
  have h := (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ target n)).trans
    ((target_mul_ratio n (by dsimp [n]; omega)).trans hg)
  have hp : 0 < 5000 * (n : ℝ) ^ 3 := by dsimp [n]; positivity
  exact (le_of_mul_le_mul_right (by simpa [mul_comm] using h) hp)

private def eligible (n : ℕ) : Prop :=
  3 ≤ n ∧ (n : ℝ) ^ 3 ≤ (1 / 5000 : ℝ) * ratio ^ n

private theorem eventually_eligible : ∀ᶠ n in atTop, eligible n := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 3 ratio_gt_one).bound
    (show (0 : ℝ) < 1 / 5000 by norm_num)
  filter_upwards [eventually_ge_atTop 3, h] with n hn hh
  refine ⟨hn, ?_⟩
  simpa only [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) 3),
    Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans ratio_gt_one.le) n)] using hh

private theorem target_tendsto : Tendsto target atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ 0.76 * n) n

/-- **Yan's lower bound for complementing Büchi automata.** There is a
lower-bound function `L : ℕ → ℕ` with `L(n) = Θ((0.76n)^n)` such that, for
every `n > 1`, some nondeterministic Büchi automaton with `n` states over a
seven-letter alphabet needs at least `L(n)` states for its complement: every
Büchi automaton recognizing the complementary language has at least `L(n)`
states. In particular the least uniform complement size `C(n)` satisfies
`C(n) ≥ L(n)` for every `n > 1`.
Source: Q. Yan, "Lower bounds for complementation of `ω`-automata via the full
automata technique", *Logical Methods in Computer Science* 4(1), 2008,
arXiv:0802.1226: the abstract, Theorem 3.5 (reduction to full automata),
Theorem 4.7 and Theorem 4.9. -/
public theorem yan_buchi_complement_lower_bound_wanted :
    ∃ L : ℕ → ℕ,
      (fun n => (L n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ => (0.76 * (n : ℝ)) ^ n) ∧
        ∀ n : ℕ, 1 < n →
          ∃ a : Buchi (Fin n) (Fin 7),
            ∀ (m : ℕ) (b : Buchi (Fin m) (Fin 7)),
              language b = (language a)ᶜ → L n ≤ m
    := by
  classical
  let L (n : ℕ) := if eligible n then ⌊target n⌋₊ else 0
  refine ⟨L, ?_, ?_⟩
  · have he : (fun n => (L n : ℝ)) =ᶠ[atTop] fun n => (⌊target n⌋₊ : ℝ) :=
      eventually_eligible.mono fun n hn => by simp [L, hn]
    exact he.trans_isTheta (Asymptotics.isEquivalent_nat_floor.comp_tendsto target_tendsto).isTheta
  · intro n _
    by_cases hn : eligible n
    · let d := n - 3
      have he : n = d + 3 := by have := hn.1; dsimp [d]; omega
      let e : Option (Reg d) ≃ Fin n := Fintype.equivFinOfCardEq (by simp [Reg]; omega)
      refine ⟨(witness d).reindex e, fun m b hb => ?_⟩
      rw [Buchi.reindex_language_eq] at hb
      have hp := hn.2
      rw [he] at hp
      have H := large_bound b hb hp
      rw [← he] at H
      have hL : L n = ⌊target n⌋₊ := by simp [L, hn]
      rw [hL]
      exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ target n)).trans H
    · exact ⟨{ Tr := fun _ _ _ => False, start := ∅, accept := ∅ },
        fun _ _ _ => by simp [L, hn]⟩

end Cslib.BuchiComplementLowerBoundWanted
