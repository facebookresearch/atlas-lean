/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

/-!
# A two-ended obstruction in an unsatisfiable binary formula

A trail uses each clause at most once, and may visit the same variable several times. In a
minimal unsatisfiable formula a longest trail has both ends on internal variables, unless
it is a cycle. In the latter case rotating the trail tests every possible starting variable.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Binary

open Finset

variable {C V : Type}

/-- Signed variables placed at the two ends of every binary clause. -/
abbrev Labelling (C V : Type) := C × Bool → V × Bool

/-- Sequence of oriented clauses with length specified separately. -/
abbrev Walk (C : Type) := ℕ → C × Bool

/-- Reverse the orientation of a clause. -/
def rev (e : C × Bool) : C × Bool := (e.1, !e.2)

/-- A single assignment satisfies the selected binary clauses. -/
def Sat (g : Labelling C V) (S : Finset C) : Prop :=
  ∃ a : V → Bool, ∀ c ∈ S, ∃ b : Bool, a (g (c,b)).1 = (g (c,b)).2

/-- Variable at the initial end of an oriented clause. -/
def start (g : Labelling C V) (e : C × Bool) : V := (g e).1

/-- Variable at the other end of an oriented clause. -/
def finish (g : Labelling C V) (e : C × Bool) : V := start g (rev e)

/-- The variable occurs with both signs in the selected clauses. -/
def Mixed (g : Labelling C V) (S : Finset C) (v : V) : Prop :=
  ∀ b : Bool, ∃ e : C × Bool, e.1 ∈ S ∧ g e = (v,b)

/-- A nonempty chain of oriented clauses without repeated clauses. -/
structure Trail (g : Labelling C V) (S : Finset C) (w : Walk C) (k : ℕ) : Prop where
  /-- The trail has positive length. -/
  pos : 0 < k
  /-- Each clause belongs to the chosen formula. -/
  mem : ∀ i < k, (w i).1 ∈ S
  /-- The trail uses no clause twice. -/
  inj : ∀ i < k, ∀ j < k, (w i).1 = (w j).1 → i = j
  /-- Adjacent orientations meet at a variable. -/
  chain : ∀ i, i+1 < k → finish g (w i) = start g (w (i+1))

/-- The given variable occurs at an internal junction of the trail. -/
def Hook (g : Labelling C V) (w : Walk C) (k : ℕ) (v : V) : Prop :=
  ∃ i : ℕ, 0 < i ∧ i < k ∧ start g (w i) = v

/-- A trail on mixed variables with both endpoints attached internally. -/
structure Bicycle (g : Labelling C V) (S : Finset C) (w : Walk C) (k : ℕ) : Prop extends
    Trail g S w k where
  /-- The initial vertex is an internal junction. -/
  first : Hook g w k (start g (w 0))
  /-- The final vertex is an internal junction. -/
  last : Hook g w k (finish g (w (k-1)))
  /-- Every starting variable carries both signs. -/
  mixed : ∀ i < k, Mixed g S (start g (w i))

variable {g : Labelling C V} {S : Finset C} {w : Walk C} {k : ℕ}

private theorem core {g : Labelling C V} {U : Finset C} (h : ¬Sat g U) :
    ∃ S ⊆ U, ¬Sat g S ∧ ∀ T : Finset C, T ⊆ S → T.card < S.card → Sat g T := by
  classical
  let A := U.powerset.filter fun T => ¬Sat g T
  have hn : A.Nonempty := ⟨U, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl U), h⟩⟩
  obtain ⟨S,hS,hs⟩ := exists_min_image A card hn
  obtain ⟨hsub,hbad⟩ := mem_filter.mp hS
  refine ⟨S,mem_powerset.mp hsub,hbad,fun T ht hlt => ?_⟩
  by_contra hb
  exact hlt.not_ge (hs T (mem_filter.mpr
    ⟨mem_powerset.mpr (ht.trans (mem_powerset.mp hsub)), hb⟩))

private theorem core_mixed (h : ¬Sat g S)
    (hmin : ∀ T : Finset C, T ⊆ S → T.card < S.card → Sat g T)
    (e : C × Bool) (he : e.1 ∈ S) : Mixed g S (start g e) := by
  classical
  intro b
  by_cases hb : (g e).2 = b
  · exact ⟨e,he,Prod.ext rfl hb⟩
  by_contra hnone
  obtain ⟨a,ha⟩ := hmin (S.erase e.1) (erase_subset _ _) (card_erase_lt_of_mem he)
  apply h
  refine ⟨Function.update a (start g e) (g e).2, fun c hc => ?_⟩
  by_cases hce : c = e.1
  · subst c
    exact ⟨e.2, Function.update_self _ _ _⟩
  obtain ⟨t,ht⟩ := ha c (mem_erase.mpr ⟨hce,hc⟩)
  refine ⟨t,?_⟩
  by_cases hv : (g (c,t)).1 = start g e
  · rw [hv, Function.update_self]
    have hne : (g (c,t)).2 ≠ b := fun heq => hnone ⟨(c,t), hc, Prod.ext hv heq⟩
    cases b <;> cases h₁ : (g e).2 <;> cases h₂ : (g (c,t)).2 <;> simp_all
  · rw [Function.update_of_ne hv, ht]

private theorem Trail.length_le (t : Trail g S w k) : k ≤ S.card := by
  rw [← card_range k]
  exact card_le_card_of_injOn (fun i => (w i).1)
    (fun i hi => t.mem _ (mem_range.mp hi))
    (fun i hi j hj => t.inj _ (mem_range.mp hi) _ (mem_range.mp hj))

private def MaximalLength (g : Labelling C V) (S : Finset C) (k : ℕ) : Prop :=
  ∀ w : Walk C, ¬ Trail g S w (k+1)

private theorem longest (h : ¬Sat g S) :
    ∃ k : ℕ, MaximalLength g S k ∧ ∃ w, Trail g S w k := by
  classical
  have hs : S.Nonempty := by
    by_contra hem
    have hz := not_nonempty_iff_eq_empty.mp hem
    exact h ⟨fun _ => false, by simp [hz]⟩
  obtain ⟨c,hc⟩ := hs
  let p (l : ℕ) := ∃ w, Trail g S w l
  have h₁ : p 1 := ⟨fun _ => (c,true), by
    exact ⟨by decide,fun _ _ => hc,by intros; omega,by intros; omega⟩⟩
  have he : 1 ≤ S.card := card_pos.mpr ⟨c,hc⟩
  let k := Nat.findGreatest p S.card
  refine ⟨k, fun v h' => ?_, Nat.findGreatest_spec he h₁⟩
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) h'.length_le ⟨v,h'⟩

private theorem Trail.left_used (t : Trail g S w k) (hm : MaximalLength g S k)
    (e : C × Bool) (he : e.1 ∈ S) (hv : start g e = start g (w 0)) :
    ∃ i < k, (w i).1 = e.1 := by
  by_contra! h
  let z : Walk C := fun i => match i with | 0 => rev e | j+1 => w j
  apply hm z
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rintro (_|i) hi
    · exact he
    · exact t.mem i (by omega)
  · rintro (_|i) hi (_|j) hj heq
    · rfl
    · exact (h j (by omega) heq.symm).elim
    · exact (h i (by omega) heq).elim
    · exact congrArg Nat.succ (t.inj i (by omega) j (by omega) heq)
  · rintro (_|i) hi
    · simpa [z,finish,rev] using hv
    · exact t.chain i (by omega)

private theorem Trail.right_used (t : Trail g S w k) (hm : MaximalLength g S k)
    (e : C × Bool) (he : e.1 ∈ S) (hv : start g e = finish g (w (k - 1))) :
    ∃ i < k, (w i).1 = e.1 := by
  by_contra! h
  let z : Walk C := fun i => if i = k then e else w i
  apply hm z
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro i hi
    by_cases h' : i = k
    · simpa [z,h'] using he
    · simpa [z,h'] using t.mem i (by omega)
  · intro i hi j hj heq
    simp only [z] at heq
    split_ifs at heq with h₁ h₂ h₃
    · omega
    · exact (h j (by omega) heq.symm).elim
    · exact (h i (by omega) heq).elim
    · exact t.inj i (by omega) j (by omega) heq
  · intro i hi
    have hne : i ≠ k := by omega
    by_cases h' : i+1 = k
    · simpa [z,hne,h',show k-1 = i by omega] using hv.symm
    · simpa [z,hne,h'] using t.chain i (by omega)

private theorem orient {x y : C × Bool} (h : x.1 = y.1) : x = y ∨ x = rev y := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases b <;> cases d <;> simp_all [rev]

private theorem Trail.either (t : Trail g S w k) (hm : MaximalLength g S k)
    (hmix : ∀ e : C × Bool, e.1 ∈ S → Mixed g S (start g e))
    (hno : ¬ Bicycle g S w k) :
    start g (w 0) = finish g (w (k-1)) ∧ ¬Hook g w k (start g (w 0)) := by
  have hk := t.pos
  have hclosed : start g (w 0) = finish g (w (k-1)) := by
    by_contra hopen
    apply hno
    refine ⟨t, ?_, ?_, fun i hi => hmix _ (t.mem i hi)⟩
    · obtain ⟨e,he,heq⟩ := hmix _ (t.mem 0 hk) (!(g (w 0)).2)
      have hv : start g e = start g (w 0) := by
        have hfst := congrArg Prod.fst heq
        exact hfst
      obtain ⟨i,hi,hc⟩ := t.left_used hm e he hv
      rcases orient hc.symm with h|h
      · subst e
        by_cases h0 : i = 0
        · subst i; have hh := congrArg Prod.snd heq; simp at hh
        · exact ⟨i,by omega,hi,hv⟩
      · subst e
        by_cases hlast : i = k-1
        · subst i; exact (hopen hv.symm).elim
        · exact ⟨i+1,by omega,by omega,(t.chain i (by omega)).symm.trans hv⟩
    · obtain ⟨e,he,heq⟩ := hmix (rev (w (k-1))) (t.mem _ (by omega))
        (!(g (rev (w (k-1)))).2)
      have hv : start g e = finish g (w (k-1)) := by
        have hfst := congrArg Prod.fst heq
        exact hfst
      obtain ⟨i,hi,hc⟩ := t.right_used hm e he hv
      rcases orient hc.symm with h|h
      · subst e
        by_cases h0 : i = 0
        · subst i; exact (hopen hv).elim
        · exact ⟨i,by omega,hi,hv⟩
      · subst e
        by_cases hlast : i = k-1
        · subst i; have hh := congrArg Prod.snd heq; simp at hh
        · exact ⟨i+1,by omega,by omega,(t.chain i (by omega)).symm.trans hv⟩
  refine ⟨hclosed, fun hhook => hno ⟨t, hhook, ?_, fun i hi => hmix _ (t.mem i hi)⟩⟩
  rwa [← hclosed]

private def next (k i : ℕ) := if i+1 < k then i+1 else 0

private theorem Trail.rotate (t : Trail g S w k) (hc : start g (w 0) = finish g (w (k - 1))) :
    Trail g S (w ∘ next k) k := by
  have hk := t.pos
  have hN (i : ℕ) : next k i < k := by unfold next; split <;> omega
  refine ⟨hk, fun i _ => t.mem _ (hN i), ?_, ?_⟩
  · intro i hi j hj he
    have h := t.inj _ (hN i) _ (hN j) he
    unfold next at h
    split_ifs at h <;> omega
  · intro i hi
    simp only [Function.comp_apply, next, hi, ↓reduceIte]
    split
    · exact t.chain _ ‹_›
    · rwa [show i+1 = k-1 by omega, eq_comm]

private theorem all_used (hm : MaximalLength g S k)
    (hmix : ∀ e : C × Bool, e.1 ∈ S → Mixed g S (start g e))
    (hno : ∀ z, ¬ Bicycle g S z k) (i : ℕ) (hi : i < k) (t : Trail g S w k) :
    (∀ j < k, start g (w j) = start g (w i) → j = i) ∧
    ∀ e : C × Bool, e.1 ∈ S → start g e = start g (w i) → ∃ j < k, (w j).1 = e.1 := by
  induction i generalizing w with
  | zero =>
    refine ⟨?_,fun e he hv => t.left_used hm e he hv⟩
    intro j hj he
    by_contra h
    exact (t.either hm hmix (hno w)).2 ⟨j,by omega,hj,he⟩
  | succ i ih =>
    have tr := t.rotate (t.either hm hmix (hno w)).1
    obtain ⟨hu,hall⟩ := ih (by omega) tr
    have hn : next k i = i+1 := by simp [next,hi]
    simp only [Function.comp_apply, hn] at hu hall
    constructor
    · intro j hj he
      cases j with
      | zero =>
        have hh := hu (k-1) (by omega) (by simpa [next,show ¬ (k-1+1 < k) by omega] using he)
        omega
      | succ j =>
        have hh := hu j (by omega) (by simpa [next,hj] using he)
        omega
    · intro e he hv
      obtain ⟨j,hj,hv'⟩ := hall e he hv
      exact ⟨next k j,by unfold next; split <;> omega,hv'⟩

private theorem core_bicycle (h : ¬Sat g S)
    (hmin : ∀ T : Finset C, T ⊆ S → T.card < S.card → Sat g T) :
    ∃ k w, Bicycle g S w k := by
  classical
  obtain ⟨k,hm,w,t⟩ := longest h
  by_contra! hn
  have huse := fun i hi => all_used hm (core_mixed h hmin) (hn k) i hi t
  have h₀ := t.mem 0 t.pos
  obtain ⟨a,ha⟩ := hmin (S.erase (w 0).1) (erase_subset _ _) (card_erase_lt_of_mem h₀)
  let On (v : V) (i : ℕ) := i < k ∧ start g (w i) = v
  let A := fun v => if hv : ∃ i, On v i then (g (w (Classical.choose hv))).2 else a v
  have hA (i : ℕ) (hi : i < k) : A (start g (w i)) = (g (w i)).2 := by
    have hx : ∃ j, On (start g (w i)) j := ⟨i,hi,rfl⟩
    dsimp only [A]
    simp only [hx, ↓reduceDIte]
    obtain ⟨hj,hv⟩ := Classical.choose_spec hx
    rw [(huse i hi).1 _ hj hv]
  apply h
  refine ⟨A,fun c hc => ?_⟩
  by_cases hh : ∃ i < k, (w i).1 = c
  · obtain ⟨i,hi,rfl⟩ := hh
    exact ⟨(w i).2,hA i hi⟩
  · have hne : c ≠ (w 0).1 := fun he => hh ⟨0,t.pos,he.symm⟩
    obtain ⟨b,hb⟩ := ha c (mem_erase.mpr ⟨hne,hc⟩)
    refine ⟨b,?_⟩
    have ho : ¬ ∃ i, On (g (c,b)).1 i := by
      rintro ⟨i,hi,hv⟩
      exact hh ((huse i hi).2 (c,b) hc hv.symm)
    simpa only [A, ho, ↓reduceDIte] using hb

-- Every unsatisfiable finite binary formula contains a two-ended obstruction.
theorem exists_bicycle {g : Labelling C V} {U : Finset C} (h : ¬Sat g U) :
    ∃ k w, Bicycle g U w k := by
  obtain ⟨S,hs,hbad,hmin⟩ := core h
  obtain ⟨k,w,b⟩ := core_bicycle hbad hmin
  refine ⟨k,w,⟨⟨b.pos,fun i hi => hs (b.mem i hi),b.inj,b.chain⟩,b.first,b.last,?_⟩⟩
  intro i hi a
  obtain ⟨e,he,hg⟩ := b.mixed i hi a
  exact ⟨e,hs he,hg⟩

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Binary
