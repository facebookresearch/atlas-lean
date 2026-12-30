/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.MatchCount
import Mathlib.Tactic.FinCases

/-!
# Encoding an obstruction by an oriented list of clauses and a token pattern
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Frame

noncomputable section

open Finset Occupancy Binary
open scoped BigOperators

variable {n : ℕ} {F : Frame n} {k : ℕ}

/-- Two distinct positions retained in each clause. -/
structure Selection (F : Frame n) where
  /-- Injective assignment of the two ends to positions. -/
  put : F.C × Bool ↪ F.P
  /-- Both ends lie in their original clause. -/
  correct : ∀ x, F.clause (put x) = x.1

-- Every valid frame admits a selection of two positions per clause.
theorem select_two (hv : F.Valid) : Nonempty (Selection F) := by
  classical
  have h (c : F.C) : Nonempty (Bool ↪ {p : F.P // F.clause p = c}) := by
    apply Function.Embedding.nonempty_of_card_le
    have he : F.arity c = Fintype.card {p : F.P // F.clause p = c} := by
      unfold Frame.arity
      rw [sum_boole, Fintype.card_subtype, Nat.cast_id]
    rw [Fintype.card_bool, ← he]
    rcases hv c with h₂|h₃ <;> omega
  let f := fun c => Classical.choice (h c)
  let put := fun x : F.C × Bool => (f x.1 x.2).val
  have hc (x : F.C × Bool) : F.clause (put x) = x.1 := (f x.1 x.2).property
  have hi : Function.Injective put := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    have hac : a = c := (hc _).symm.trans ((congrArg F.clause he).trans (hc _))
    subst c
    exact Prod.ext rfl ((f a).injective (Subtype.ext he))
  exact ⟨⟨⟨put,hi⟩,hc⟩⟩

private def Selection.lab (s : Selection F) (π : F.P ≃ F.T) : Labelling F.C (Fin n) :=
  fun a => F.label (π (s.put a))

private theorem of_loss (s : Selection F) (π : F.P ≃ F.T) (h : ¬F.Holds π) :
    ∃ l w, Bicycle (s.lab π) univ w l := by
  apply exists_bicycle
  rintro ⟨a,ha⟩
  apply h
  refine ⟨a,fun c => ?_⟩
  obtain ⟨b,hb⟩ := ha c (mem_univ _)
  exact ⟨s.put (c,b),s.correct _,hb⟩

private theorem is_both (s : Selection F) (π : F.P ≃ F.T) (v : Fin n)
    (h : Mixed (s.lab π) univ v) : F.both v := by
  have hpos (a : Bool) : 1 ≤ count F.label (v,a) := by
    obtain ⟨e,_,he⟩ := h a
    unfold Occupancy.count
    rw [sum_boole, Nat.cast_id]
    exact card_pos.mpr ⟨π (s.put e), mem_filter.mpr ⟨mem_univ _,he⟩⟩
  exact ⟨hpos _,hpos _⟩

private def makeJoint (t u : F.T) (h : (F.label t).1 = (F.label u).1)
    (hm : F.both (F.label u).1) (hne : t ≠ u) : F.Joint :=
  let f : Fin 2 → F.fiber (F.label u).1 := fun i => if i = 0 then ⟨t,h⟩ else ⟨u,rfl⟩
  have hi : Function.Injective f := by
    intro a b hab
    have he := congrArg (fun z : F.fiber (F.label u).1 => z.val) hab
    fin_cases a <;> fin_cases b <;> simp [f,hne,hne.symm] at he ⊢
  ⟨⟨_,hm⟩,⟨f,hi⟩⟩

/-- A list of oriented clauses, indexed from zero to `k`. -/
abbrev Arcs (F : Frame n) (k : ℕ) := Fin (k+1) → F.C × Bool

/-- One of the two ends of a clause in the list. -/
abbrev Port (k : ℕ) := Fin (k+1) × Bool

/-- Position addressed by a port of the oriented clause list. -/
def query (s : Selection F) (a : Arcs F k) (p : Port k) : F.P :=
  s.put (if p.2 then a p.1 else rev (a p.1))

private theorem query_inj (s : Selection F) {π : F.P ≃ F.T} {l : ℕ} {w : Walk F.C}
    (t : Trail (s.lab π) univ w l) (hk : k + 1 ≤ l) :
    Function.Injective (query s (k := k) (fun i => w i.val)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ he
  have h := s.put.injective he
  have he' : (w i.val).1 = (w j.val).1 := by
    have h' := congrArg Prod.fst h
    cases b <;> cases c <;> exact h'
  have e : i = j := Fin.ext (t.inj _ (by omega) _ (by omega) he')
  subst j
  have h' := congrArg Prod.snd h
  cases b <;> cases c <;> simp [rev] at h' ⊢

open Classical in
/-- Token prescribed at a port by the chosen pattern. -/
def answer {short : Bool} (p : Pattern F k short) (a : Port k) : F.T :=
  if a.2 then
    if h : a.1.val = 0 then p.2.1.val
    else ((p.1 ⟨a.1.val-1,by omega⟩).2 1).val
  else
    if h : a.1.val < k then ((p.1 ⟨a.1.val,h⟩).2 0).val
    else p.2.2.val

open Classical in
/-- A list and pattern prescribe distinct positions with the matched tokens indicated. -/
def Encoded (s : Selection F) (π : F.P ≃ F.T) (k : ℕ) (short : Bool) : Prop :=
  ∃ a : Arcs F k, ∃ p : Pattern F k short,
    Function.Injective (query s a) ∧ ∀ i, π (query s a i) = answer p i

private theorem encode (s : Selection F) (π : F.P ≃ F.T) {l : ℕ} {w : Walk F.C}
    (t : Bicycle (s.lab π) univ w l) (hk : k + 1 ≤ l) (short : Bool)
    (hshort : short = true → k + 1 = l) : Encoded s π k short := by
  classical
  let L := fun i => π (s.put (w i))
  let R := fun i => π (s.put (rev (w i)))
  have hmatch (i : Fin k) : (F.label (R i.val)).1 = (F.label (L (i.val+1))).1 :=
    t.chain _ (by omega)
  have hm (i : Fin k) : F.both (F.label (L (i.val+1))).1 :=
    is_both s π _ (t.mixed _ (by omega))
  have hne (i : Fin k) : R i.val ≠ L (i.val+1) := by
    intro h
    have he : rev (w i.val) = w (i.val+1) := s.put.injective (π.injective h)
    have hc := congrArg Prod.fst he
    have hl := t.inj i.val (by omega) (i.val+1) (by omega) hc
    omega
  let Z : F.PairWord k := fun i => makeJoint (R i.val) (L (i.val+1)) (hmatch i) (hm i) (hne i)
  have heL (i : Fin k) : ((Z i).2 1).val = L (i.val + 1) := rfl
  have heR (i : Fin k) : ((Z i).2 0).val = R i.val := rfl
  have ha (x : F.T) (h : short = true → Hook (s.lab π) w l (F.label x).1) :
      x ∈ allowed Z short := by
    cases short with
    | false => simp [allowed]
    | true =>
      obtain ⟨j,hj,hj',hh⟩ := h rfl
      have hl := hshort rfl
      have hjk : j-1 < k := by omega
      simp only [allowed, ↓reduceIte]
      refine mem_biUnion.mpr ⟨⟨j-1,hjk⟩,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      change (F.label x).1 = (F.label (L (j-1+1))).1
      rw [Nat.sub_add_cancel hj]
      exact hh.symm
  have hfirst : L 0 ∈ allowed Z short := ha _ (fun _ => t.first)
  have hlast : R k ∈ allowed Z short := ha _ (fun h => by
    have he := hshort h
    have hh := t.last
    rw [show l-1=k by omega] at hh
    exact hh)
  let p : Pattern F k short := ⟨Z,⟨L 0,hfirst⟩,⟨R k,hlast⟩⟩
  refine ⟨(fun i => w i.val),p,query_inj s t.toTrail hk,?_⟩
  rintro ⟨i,b⟩
  cases b with
  | false =>
    by_cases hi : i.val < k
    · simpa only [query,answer,p,hi,↓reduceDIte,Bool.false_eq_true,↓reduceIte] using
        (heR ⟨i.val,hi⟩).symm
    · have h : i.val = k := by omega
      change R i.val = answer p (i,false)
      simp [answer,p,h]
  | true =>
    change L i.val = answer p (i,true)
    by_cases hi : i.val = 0
    · simp [answer,p,hi]
    · simp only [answer,p,hi,↓reduceDIte,↓reduceIte]
      rw [heL]
      simp only [Nat.sub_add_cancel (show 1 ≤ i.val by omega)]

-- With two positions selected per clause, a failing matching has a short obstruction or a long
-- prefix.
theorem loss_covered (s : Selection F) (π : F.P ≃ F.T) (K : ℕ) (h : ¬F.Holds π) :
    Encoded s π K false ∨ ∃ k ∈ range K, Encoded s π k true := by
  obtain ⟨l,w,t⟩ := of_loss s π h
  have hp := t.pos
  by_cases hlong : K+1 ≤ l
  · exact Or.inl (encode s π t hlong false (by simp))
  · exact Or.inr ⟨l-1, mem_range.mpr (by omega), encode s π t (by omega) true (by intros; omega)⟩

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Frame
