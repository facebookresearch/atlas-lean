/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.ThomassenEdgeDisjointHamiltonCycles.PathCover
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith

/-!
# Closing the cover through spacer paths

An auxiliary arc records that one end can be extended along its arm to make the
join. First join ordinary endpoints to terminals. The number of terminal starts plus
the number of terminal ends minus the number of paths is invariant. After these joins
both ends of each path are terminals. Hall's theorem then puts one spacer in each gap.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.TournamentPaths

open MathlibExt.Combinatorics.TransitiveSubtournamentLogErdosProblem1216Wanted
open Finset List

variable {V : Type*} {R : V → V → Prop} {P Q S : Finset V} {C E : List (List V)}
  {D m n k r d H : ℕ}

/-- The predicate `p` holds on `S` apart from at most `D` exceptions. -/
private def Near (S : Finset V) (D : ℕ) (p : V → Prop) : Prop :=
  ∃ N : Finset V, N.card ≤ D ∧ ∀ v ∈ S, v ∉ N → p v

/-- A nonempty chain whose last vertex sends an arc to its first. -/
def CyclicChain (R : V → V → Prop) (l : List V) : Prop :=
  l ≠ [] ∧ l.IsChain R ∧ ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, R x y

private theorem near_other {p : V → Prop} {l : List V} [DecidableEq V]
    (h : Near S D p) (hn : l.Nodup) (hl : D + 1 < (l.filter (· ∈ S)).length) (z : V) :
    ∃ v ∈ l, v ∈ S ∧ p v ∧ v ≠ z := by
  obtain ⟨N, hN, he⟩ := h
  have he' := toFinset_card_of_nodup (hn.filter (fun v => decide (v ∈ S)))
  obtain ⟨v, hv, hn⟩ := exists_mem_notMem_of_card_lt_card
    ((card_insert_le z N).trans_lt ((Nat.succ_le_succ hN).trans_lt (hl.trans_eq he'.symm)))
  obtain ⟨hm, hs⟩ := List.mem_filter.mp (mem_toFinset.mp hv)
  have hs' := of_decide_eq_true hs
  exact ⟨v, hm, hs', he _ hs' (fun h => hn (Finset.mem_insert_of_mem h)),
    fun e => hn (Finset.mem_insert.mpr (Or.inl e))⟩

private theorem join_two (hc : Chains R C) {a b : List V} {x y : V}
    (ha : a ∈ C) (hb : b ∈ C) (hne : a ≠ b) (hx : a.getLast? = some x)
    (hy : b.head? = some y) (h : R x y) :
    ∃ E, Chains R E ∧ C.flatten.Perm E.flatten ∧ (starts C).Perm (y :: starts E) ∧
      (ends C).Perm (x :: ends E) ∧ (∀ u v, Uses C u v → Uses E u v) ∧ C.length = E.length + 1 := by
  classical
  let L := (C.erase a).erase b
  have e : C.Perm (a :: b :: L) := (perm_cons_erase ha).trans
    ((perm_cons_erase ((List.mem_erase_of_ne hne.symm).mpr hb)).cons a)
  have h₁ := hc _ ha
  have h₂ := hc _ hb
  refine ⟨(a ++ b) :: L, ?_, e.flatten.trans ?_, (e.filterMap head?).trans ?_,
    (e.filterMap getLast?).trans ?_, ?_, ?_⟩
  · intro p hp
    rcases mem_cons.mp hp with rfl | hp
    · exact ⟨by simp [h₁.1], h₁.2.append h₂.2 (by simpa [hx, hy])⟩
    · exact hc _ (e.mem_iff.mpr (by simp [hp]))
  · simp only [flatten_cons, List.append_assoc, Perm.refl]
  · simp only [starts, filterMap_cons, hy, head?_append_of_ne_nil a h₁.1]
    cases a.head? <;> simp [Perm.swap]
  · simp only [ends, filterMap_cons, hx, getLast?_append_of_ne_nil a h₂.1, Perm.refl]
  · rintro u v ⟨q, hq, hp⟩
    rcases mem_cons.mp (e.mem_iff.mp hq) with rfl | hq
    · exact ⟨_, mem_cons_self, hp.trans infix_append_left⟩
    rcases mem_cons.mp hq with rfl | hq
    · exact ⟨_, mem_cons_self, hp.trans infix_append_right⟩
    exact ⟨q, mem_cons_of_mem _ hq, hp⟩
  · exact e.length_eq

private theorem group [DecidableEq V] {C : List (List V)}
    (hc : Chains R C) (hn : C.flatten.Nodup) (hd : D + 1 < m)
    (hs : ∀ y ∈ starts C, y ∉ P → Near Q D fun x => R x y)
    (ht : ∀ x ∈ ends C, x ∉ Q → Near P D (R x))
    (hm : C.length + m ≤ ((starts C).filter (· ∈ P)).length + ((ends C).filter (· ∈ Q)).length) :
    ∃ E, Chains R E ∧ C.flatten.Perm E.flatten ∧ (∀ u v, Uses C u v → Uses E u v) ∧
      m ≤ E.length ∧ E.length ≤ C.length ∧ (∀ y ∈ starts E, y ∈ P) ∧ ∀ x ∈ ends E, x ∈ Q := by
  obtain ⟨h₁, h₂⟩ := endpoint_lengths hc
  have hs' := length_filter_le (fun v => decide (v ∈ P)) (starts C)
  have ht' := length_filter_le (fun v => decide (v ∈ Q)) (ends C)
  by_cases done : (∀ y ∈ starts C, y ∈ P) ∧ (∀ x ∈ ends C, x ∈ Q)
  · exact ⟨C, hc, .refl _, fun _ _ => id, by omega, le_rfl, done⟩
  have step : ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ ∃ x y, a.getLast? = some x ∧ b.head? = some y ∧
      R x y ∧ (y ∉ P ∨ x ∉ Q) := by
    rcases not_and_or.mp done with bad | bad
    · push Not at bad
      obtain ⟨y, hy, hpy⟩ := bad
      obtain ⟨b, hb, hby⟩ := List.mem_filterMap.mp hy
      obtain ⟨x, hx, _, he, ne⟩ := near_other (hs y hy hpy) (ends_nodup hn)
        (by omega) (b.getLast (hc _ hb).1)
      obtain ⟨a, ha, hax⟩ := List.mem_filterMap.mp hx
      refine ⟨a, ha, b, hb, ?_, x, y, hax, hby, he, Or.inl hpy⟩
      rintro rfl
      exact ne (Option.some.inj (hax.symm.trans (getLast?_eq_some_getLast _)))
    · push Not at bad
      obtain ⟨x, hx, hqx⟩ := bad
      obtain ⟨a, ha, hax⟩ := List.mem_filterMap.mp hx
      obtain ⟨y, hy, _, he, ne⟩ := near_other (ht x hx hqx) (starts_nodup hn)
        (by omega) (a.head (hc _ ha).1)
      obtain ⟨b, hb, hby⟩ := List.mem_filterMap.mp hy
      refine ⟨a, ha, b, hb, ?_, x, y, hax, hby, he, Or.inr hqx⟩
      rintro rfl
      exact ne (Option.some.inj (hby.symm.trans (head?_eq_some_head _)))
  obtain ⟨a, ha, b, hb, hne, x, y, hx, hy, he, hor⟩ := step
  obtain ⟨L, hL, ep, es, et, ek, el⟩ := join_two hc ha hb hne hx hy he
  have hL' : L.length + m ≤ ((starts L).filter (· ∈ P)).length +
      ((ends L).filter (· ∈ Q)).length := by
    rw [(es.filter (· ∈ P)).length_eq, (et.filter (· ∈ Q)).length_eq] at hm
    by_cases h : y ∈ P
    · have h' := hor.resolve_left (not_not.mpr h)
      simp only [List.filter_cons, decide_eq_true_eq, h, h', ite_true, ite_false, length_cons] at hm
      omega
    · by_cases h' : x ∈ Q <;>
        simp only [List.filter_cons, decide_eq_true_eq, h, h', ite_true, ite_false,
          length_cons] at hm <;> omega
  obtain ⟨E, hE, e, keep, lo, hi, hh⟩ := group hL (ep.nodup_iff.mp hn) hd
    (fun v hv => hs v (es.mem_iff.mpr (mem_cons_of_mem _ hv)))
    (fun v hv => ht v (et.mem_iff.mpr (mem_cons_of_mem _ hv))) hL'
  exact ⟨E, hE, ep.trans e, fun u v h => keep u v (ek u v h), lo, by omega, hh⟩
termination_by C.length
decreasing_by omega

private theorem pull_near {g : Fin m → V} (hg : Function.Injective g) (hs : ∀ i, g i ∈ S)
    {p : V → Prop} (h : Near S D p) : Near univ D (fun i => p (g i)) := by
  classical
  obtain ⟨N, hn, h⟩ := h
  refine ⟨univ.filter (fun i => g i ∈ N), ?_, fun i _ hi => h _ (hs i)
    (fun e => hi (Finset.mem_filter.mpr ⟨mem_univ _, e⟩))⟩
  exact (card_le_card_of_injOn g (fun _ h => (Finset.mem_filter.mp h).2) hg.injOn).trans hn

private theorem hall {G : Fin m → Fin m → Prop} (hd : 2 * D < m)
    (h₁ : ∀ i, Near univ D (G i)) (h₂ : ∀ j, Near univ D fun i => G i j) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, G i (σ i) := by
  classical
  let t (i) := univ.filter (G i)
  have bound (L : Finset (Fin m)) : L.card ≤ (L.biUnion t).card := by
    by_cases small : L.card ≤ D
    · by_cases nonempty : L.Nonempty
      · obtain ⟨i, hi⟩ := nonempty
        obtain ⟨N, hn, he⟩ := h₁ i
        have sub : univ \ N ⊆ L.biUnion t := by
          intro v hv
          obtain ⟨hm, hN⟩ := mem_sdiff.mp hv
          exact mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hm, he v hm hN⟩⟩
        refine le_trans ?_ (card_le_card sub)
        rw [card_sdiff_of_subset (subset_univ _), card_fin]
        omega
      · simp [not_nonempty_iff_eq_empty.mp nonempty]
    · apply card_le_card
      intro j _
      obtain ⟨N, hn, he⟩ := h₂ j
      obtain ⟨i, hi, hN⟩ := exists_mem_notMem_of_card_lt_card (show N.card < L.card by omega)
      exact mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨mem_univ _, he _ (mem_univ _) hN⟩⟩
  obtain ⟨σ, hi, he⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp bound
  exact ⟨Equiv.ofBijective σ ⟨hi, Finite.surjective_of_injective hi⟩,
    fun i => (Finset.mem_filter.mp (he i)).2⟩

private theorem cyclic_blocks (l : Fin m → List V) (hm : 0 < m)
    (h : ∀ i, l i ≠ [] ∧ (l i).IsChain R)
    (he : ∀ i, ∀ x ∈ (l i).getLast?, ∀ y ∈ (l (finRotate m i)).head?, R x y) :
    CyclicChain R (List.ofFn l).flatten := by
  cases m with
  | zero => omega
  | succ m =>
    have first : (List.ofFn l).flatten.head? = (l 0).head? := by
      rw [ofFn_succ, flatten_cons, head?_append_of_ne_nil _ (h _).1]
    have last : (List.ofFn l).flatten.getLast? = (l (Fin.last m)).getLast? := by
      rw [ofFn_succ', concat_eq_append, flatten_append, flatten_cons, flatten_nil,
        List.append_nil, getLast?_append_of_ne_nil _ (h _).1]
    refine ⟨?_, ?_, ?_⟩
    · intro e
      rw [e] at first
      exact (h 0).1 (head?_eq_none_iff.mp first.symm)
    · have hn : [] ∉ List.ofFn l := by
        intro h'
        obtain ⟨i, e⟩ := mem_ofFn.mp h'
        exact (h i).1 e
      apply (isChain_flatten hn).mpr
      constructor
      · intro q hq
        obtain ⟨i, rfl⟩ := mem_ofFn.mp hq
        exact (h i).2
      · apply isChain_iff_getElem.mpr
        intro i hi
        rw [List.getElem_ofFn, List.getElem_ofFn]
        have e : i < m := by simp only [length_ofFn] at hi; omega
        simpa only [finRotate_of_lt e] using he ⟨i, by omega⟩
    · rw [last, first]
      simpa using he (Fin.last m)

private theorem interleave (l q : Fin m → List V) :
    (List.ofFn (fun i => l i ++ q i)).flatten.Perm
      ((List.ofFn l).flatten ++ (List.ofFn q).flatten) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [ofFn_succ, flatten_cons, List.append_assoc]
    apply Perm.append_left
    have hp := ih (fun i => l i.succ) (fun i => q i.succ)
    refine (hp.append_left (q 0)).trans ?_
    simpa only [List.append_assoc] using
      (perm_append_comm (l₁ := q 0) (l₂ := (ofFn fun i => l i.succ).flatten)).append_right
        (ofFn fun i => q i.succ).flatten

private theorem endpoints (hc : Chains R C) (hn : C.flatten.Nodup) (hl : C.length = m) :
    ∃ (l : Fin m → List V) (s t : Fin m → V), List.ofFn l = C ∧
      Function.Injective s ∧ Function.Injective t ∧
      ∀ i, l i ∈ C ∧ (l i).head? = some (s i) ∧ (l i).getLast? = some (t i) := by
  subst m
  have hn' (i) := (hc _ (C.get_mem i)).1
  let s (i) := (C.get i).head (hn' i)
  let t (i) := (C.get i).getLast (hn' i)
  have inj (f : Fin C.length → V) (h : ∀ i, f i ∈ C.get i) : Function.Injective f := by
    have hd := pairwise_iff_getElem.mp (nodup_flatten.mp hn).2
    have lt {i j : Fin C.length} (hij : i < j) (e : f i = f j) : False :=
      hd i.val j.val i.isLt j.isLt hij (h i) (e.symm ▸ h j)
    intro i j e
    rcases lt_trichotomy i j with h | h | h
    · exact (lt h e).elim
    · exact h
    · exact (lt h e.symm).elim
  exact ⟨C.get, s, t, ofFn_get _, inj s (fun _ => head_mem _), inj t (fun _ => getLast_mem _),
    fun i => ⟨C.get_mem _, head?_eq_some_head _, getLast?_eq_some_getLast _⟩⟩

private theorem close_cover (hc : Chains R C) (hn : C.flatten.Nodup)
    (he : Chains R E) (hn' : E.flatten.Nodup) (hl : E.length = C.length)
    (hd : 4 * D < C.length) (hs : ∀ x ∈ starts C, x ∈ P) (ht : ∀ y ∈ ends C, y ∈ Q)
    (hu : ∀ x ∈ E.flatten, x ∈ S)
    (h₁ : ∀ v ∈ S, Near P D (R v)) (h₂ : ∀ v ∈ S, Near Q D fun x => R x v)
    (h₃ : ∀ x ∈ P, Near S D fun v => R v x) (h₄ : ∀ x ∈ Q, Near S D (R x)) :
    ∃ l, CyclicChain R l ∧ l.Perm (C.flatten ++ E.flatten) ∧ ∀ u v, Uses C u v → [u, v] <:+: l := by
  obtain ⟨l, a, b, el, ia, ib, lmem⟩ := endpoints hc hn rfl
  obtain ⟨q, s, t, eq, is, it, qmem⟩ := endpoints he hn' hl
  have ha (i) : a i ∈ P := hs _ (List.mem_filterMap.mpr ⟨_, (lmem i).1, (lmem i).2.1⟩)
  have hb (i) : b i ∈ Q := ht _ (List.mem_filterMap.mpr ⟨_, (lmem i).1, (lmem i).2.2⟩)
  have hsa (i) : s i ∈ S := hu _ (List.mem_flatten.mpr
    ⟨_, (qmem i).1, mem_of_head? (qmem i).2.1⟩)
  have hta (i) : t i ∈ S := hu _ (List.mem_flatten.mpr
    ⟨_, (qmem i).1, mem_of_getLast? (qmem i).2.2⟩)
  let rot := finRotate C.length
  let G (i j) := R (b i) (s j) ∧ R (t j) (a (rot i))
  have both {p p' : Fin C.length → Prop} (h : Near univ D p) (h' : Near univ D p') :
      Near univ (2 * D) fun i => p i ∧ p' i := by
    obtain ⟨N, hN, he⟩ := h
    obtain ⟨M, hM, he'⟩ := h'
    refine ⟨N ∪ M, (card_union_le _ _).trans (by omega), ?_⟩
    exact fun i hi h => ⟨he _ hi fun e => h (mem_union_left _ e),
      he' _ hi fun e => h (mem_union_right _ e)⟩
  obtain ⟨σ, hσ⟩ := hall (G := G) (D := 2 * D) (by omega)
    (fun i => both (pull_near is hsa (h₄ _ (hb i))) (pull_near it hta (h₃ _ (ha (rot i)))))
    (fun j => both (pull_near ib hb (h₂ _ (hsa j)))
      (pull_near (ia.comp rot.injective) (fun i => ha (rot i)) (h₁ _ (hta j))))
  let w (i) := l i ++ q (σ i)
  have hL (i) := hc _ (lmem i).1
  have hQ (i) := he _ (qmem i).1
  have hW (i) : w i ≠ [] ∧ (w i).IsChain R := by
    refine ⟨by simp [w, (hL i).1], (hL i).2.append (hQ _).2 ?_⟩
    simpa only [(lmem i).2.2, (qmem (σ i)).2.1, Option.mem_def, Option.some.injEq,
      forall_eq'] using (hσ i).1
  refine ⟨(ofFn w).flatten, cyclic_blocks w (by omega) hW ?_, ?_, ?_⟩
  · intro i
    dsimp only [w]
    rw [getLast?_append_of_ne_nil _ (hQ _).1, head?_append_of_ne_nil _ (hL _).1,
      (qmem (σ i)).2.2, (lmem _).2.1]
    simpa only [Option.mem_def, Option.some.injEq, forall_eq'] using (hσ i).2
  · refine (interleave l (q ∘ σ)).trans ?_
    rw [el, ← eq]
    exact ((σ.ofFn_comp_perm q).flatten).append_left _
  · rintro x y ⟨p, hp, h⟩
    rw [← el] at hp
    obtain ⟨i, rfl⟩ := mem_ofFn.mp hp
    have hw : w i ∈ ofFn w := mem_ofFn.mpr ⟨i, rfl⟩
    exact h.trans (infix_append_left.trans (List.infix_of_mem_flatten hw))

namespace Reservations

variable {T F : Fin n → Fin n → Prop} (A : Fans T k r d H) (j : Fin k)

/-- The auxiliary arc `u → v` is present if `R u v`, if `u` sends an `R`-arc into an
entry arm with terminal `v`, or if some vertex of an exit arm with terminal `u` sends
an `R`-arc to `v`. -/
def via (R : Fin n → Fin n → Prop) (u v : Fin n) : Prop :=
  R u v ∨ (∃ i, v = (A.arm j (false, i)).tip ∧ ∃ w ∈ (A.arm j (false, i)).full, R u w) ∨
    ∃ i, u = (A.arm j (true, i)).tip ∧ ∃ w ∈ (A.arm j (true, i)).full, R w v

private theorem near_tips (hf : Sparse F D) (b : Bool) (v : Fin n) (hv : v ∉ A.bad b) :
    Near (tips A j b) D (orient (via A j (free T F)) b v) := by
  classical
  obtain ⟨N, hn, h⟩ := hf v
  let I := univ.filter (fun i => ∃ x ∈ (A.arm j (b, i)).full, x ∈ N)
  have size : I.card ≤ D := by
    have chooseX (i : ↥I) : ∃ x ∈ (A.arm j (b, i.val)).full, x ∈ N :=
      (Finset.mem_filter.mp i.property).2
    choose x hx hN using chooseX
    have inj : Function.Injective x := by
      intro i i' e
      have h' := A.unique _ _ _ _ _ (hx i) (show x i ∈ (A.arm j (b, i'.val)).full by
        rw [e]; exact hx i')
      exact Subtype.ext (Prod.mk.inj h'.1).2
    have hle : univ.image x ⊆ N := image_subset_iff.mpr fun i _ => hN i
    have := (card_le_card hle).trans hn
    rwa [card_image_of_injective _ inj, card_univ, Fintype.card_coe] at this
  refine ⟨I.image fun i => (A.arm j (b, i)).tip, card_image_le.trans size, ?_⟩
  intro u hu hbad
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨x, hx, he⟩ := A.good j b v hv i
  have no : ¬(F v x ∨ F x v) := fun e => hbad (mem_image_of_mem _
    (Finset.mem_filter.mpr ⟨mem_univ i, x, hx, h _ e⟩))
  cases b
  · exact Or.inr (Or.inl ⟨i, rfl, x, hx, he, fun e => no (Or.inl e)⟩)
  · exact Or.inr (Or.inr ⟨i, rfl, x, hx, he, fun e => no (Or.inr e)⟩)

private theorem near_fill (hf : Sparse F D) (B : Reservations A) (b : Bool) (u : Fin n)
    (hu : u ∈ tips A j b) :
    Near B.fill (D * (d + 1)) (fun v => orient (via A j (free T F)) b v u) := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  choose N hn he using hf
  let S := (A.arm j (b, i)).full.toFinset
  have hS : S.card ≤ d + 1 := (toFinset_card_le _).trans (A.length j _)
  refine ⟨S.biUnion N, (card_biUnion_le_card_mul S N D fun x _ => hn x).trans ?_, ?_⟩
  · rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hS
  intro v hv hn
  obtain ⟨x, hx, h⟩ := A.good j b v ((B.fresh v hv).2 b) i
  have no : ¬(F x v ∨ F v x) := fun e =>
    hn (mem_biUnion.mpr ⟨x, mem_toFinset.mpr hx, he _ _ e⟩)
  cases b
  · exact Or.inr (Or.inl ⟨i, rfl, x, hx, h, fun e => no (Or.inr e)⟩)
  · exact Or.inr (Or.inr ⟨i, rfl, x, hx, h, fun e => no (Or.inl e)⟩)

variable {A} (B : Reservations A)

/-- In a tournament with forbidden incidence at most `D`, assume the reserved arcs
of the round are free, `k * (2 * r) * (d + 1) ≤ H`, `2 * r ≤ H`, and
`r > 4 * (D + 1) + 4 * D * (d + 1) + D + 1`. There is a simple cyclic chain in the
auxiliary relation covering exactly the vertices outside the bodies, with every
locked pair consecutive even before the closing arc. -/
theorem close_round (ht : IsTournament T) (hf : Sparse F D)
    (ha : ∀ x y, B.needs j x y → ¬ F x y) (hs : k * (2 * r) * (d + 1) ≤ H)
    (hr : 2 * r ≤ H) (hD : 4 * (D + 1) + 4 * (D * (d + 1)) + D + 1 < r) :
    ∃ l, CyclicChain (via A j (free T F)) l ∧ l.Nodup ∧ (∀ v, v ∈ l ↔ v ∉ A.bodies j) ∧
      ∀ v ∈ A.bodies j, [B.x j v, B.y j v] <:+: l := by
  let R := via A j (free T F)
  have lift {L} (h : Chains (free T F) L) : Chains R L := fun l hl =>
    ⟨(h l hl).1, (h l hl).2.imp fun _ _ e => Or.inl e⟩
  obtain ⟨C, h⟩ := B.repaired_cover j ht hf ha hs hr (by omega)
  have bound {l : List (Fin n)} {b} (h : ∀ x, x ∈ tips A j b → x ∈ l) :
      r ≤ (l.filter (· ∈ tips A j b)).length := by
    have sub : tips A j b ⊆ (l.filter (· ∈ tips A j b)).toFinset := fun x hx =>
      mem_toFinset.mpr (List.mem_filter.mpr ⟨h x hx, by simpa using hx⟩)
    exact (tips_card A j b).ge.trans ((card_le_card sub).trans (toFinset_card_le _))
  have h₁ := bound h.heads
  have h₂ := bound h.tails
  have h₃ := h.count
  obtain ⟨L, hc, hp, hk, hlow, hhigh, hl, hr'⟩ := group (P := tips A j false)
    (Q := tips A j true) (m := r - 4 * (D + 1)) (D := D) (lift h.chain) h.simple (by omega)
    (fun y hy hey => near_tips A j hf true y (h.inGood y hy hey))
    (fun x hx hex => near_tips A j hf false x (h.outGood x hx hex)) (by omega)
  obtain ⟨E, he, hn, hem, hlen⟩ := cover ht hf B.fill
  have len : E.flatten.length = 2 * r := by
    have eq : E.flatten.toFinset = B.fill := Finset.ext fun v => mem_toFinset.trans (hem v)
    rw [← toFinset_card_of_nodup hn, eq, B.size]
  obtain ⟨W, hw, eq, count⟩ := split_cover he (m := L.length) (by omega) (by omega)
  have hW : W.flatten.Nodup := eq.symm ▸ hn
  have mem (v) : v ∈ W.flatten ↔ v ∈ B.fill := by rw [eq, hem]
  have hL := hp.nodup_iff.mp h.simple
  have near (b v) (hv : v ∈ B.fill) :
      Near (tips A j b) (D * (d + 1)) (orient R b v) := by
    obtain ⟨N, hN, he⟩ := near_tips A j hf b v ((B.fresh _ hv).2 b)
    exact ⟨N, hN.trans (by nlinarith), he⟩
  obtain ⟨l, hring, hperm, lock⟩ := close_cover (D := D * (d + 1)) hc hL (lift hw) hW count
    (by omega) hl hr' (fun x hx => (mem x).mp hx) (near false) (near true)
    (near_fill A j hf B false) (near_fill A j hf B true)
  have core' (v) : v ∈ L.flatten ↔ v ∉ A.bodies j ∧ v ∉ B.fill := by
    rw [← hp.mem_iff, h.mem, core]
    simp
  refine ⟨l, hring, hperm.nodup_iff.mpr (hL.append hW ?_), ?_,
    fun v hv => lock _ _ (hk _ _ (h.locks v hv))⟩
  · exact fun v h h' => ((core' v).mp h).2 ((mem _).mp h')
  · intro v
    rw [hperm.mem_iff, mem_append, core', mem]
    have avoid (hv : v ∈ B.fill) (hb : v ∈ A.bodies j) : False := by
      obtain ⟨i, hi⟩ := A.mem_bodies.mp hb
      exact (B.fresh _ hv).1 (A.mem_all (A.body_full hi))
    tauto

end Reservations

end MathlibExt.GraphTheory.TournamentPaths
