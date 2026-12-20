/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame

@[expose] public section

/-! # A static series of self-delimiting tape emissions -/

namespace Cslib.Complexity.PolynomialEncoding

open Function _root_.Turing MetaMathlibExt.TM2Program
open MetaMathlibExt.BitstringEncoding

variable {K L : Type} [DecidableEq K]

/- Proof that a finite chain of named labels consumes distinct fields in order. -/
inductive FrameSeries (M : L → TM2.Stmt (fun _ : K => Bool) L Bool) (rev : K) :
    L → L → List K → Prop where
  | nil (label : L) : FrameSeries M rev label label []
  | cons {a : K} {first mid last : L} {rest : List K} :
      M first = emitFrame a rev some id first mid → a ≠ rev → a ∉ rest →
      FrameSeries M rev mid last rest → FrameSeries M rev first last (a::rest)

omit [DecidableEq K] in
lemma FrameSeries.not_mem_rev {M : L → TM2.Stmt (fun _ : K => Bool) L Bool} {rev : K}
    {first last : L} {ks : List K} (h : FrameSeries M rev first last ks) : rev ∉ ks := by
  induction h with
  | nil => simp
  | cons _ hne _ _ ih => exact fun hh => (List.mem_cons.mp hh).elim hne.symm ih

/- Size of the fields to consume, plus their exact delimiter overhead in steps. -/
def seriesTime (S : K → List Bool) (fields : List K) : ℕ :=
  (fields.map fun k => (S k).length+1).sum

/- The stream produced by a chain, in forward order. -/
def seriesBits (S : K → List Bool) (fields : List K) : List Bool :=
  fields.flatMap fun k => delimit (S k)

omit [DecidableEq K] in
lemma seriesBits_length (S : K → List Bool) (ks : List K) :
    (seriesBits S ks).length = (ks.map fun k => 2*(S k).length+1).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [seriesBits,List.flatMap_cons,List.length_append,length_delimit,List.map_cons,
      List.sum_cons]
    exact congrArg (fun n => 2*(S k).length+1+n) ih

/- Consume the field tapes, prepend their reversal to the accumulator, and frame everything else. -/
theorem FrameSeries.run {M : L → TM2.Stmt (fun _ : K => Bool) L Bool} {rev : K}
    {first last : L} {ks : List K} (h : FrameSeries M rev first last ks) (S : K → List Bool) (v :
      Bool) :
    ∃ w T, RunLe M (seriesTime S ks) ⟨some first,v,S⟩ ⟨some last,w,T⟩ ∧
      T rev = (seriesBits S ks).reverse ++ S rev ∧
      (∀ k ∈ ks, T k = []) ∧ (∀ k, k ≠ rev → k ∉ ks → T k = S k) := by
  induction h generalizing S v with
  | nil =>
    refine ⟨v,S,(Run.zero _).le le_rfl,?_⟩
    simp [seriesBits]
  | @cons a first mid last rest hM ha hnot hRest ih =>
    obtain ⟨U,hu,hU,hrev,hframe⟩ := emitFrame_run (M := M) hM ha id (fun _ => rfl)
      (S a) [] v S (by simp [EndsBitBlock]) (by simp)
    obtain ⟨w,T,hr,ht,hDone,hTail⟩ := ih U false
    have hAgree (k : K) (hk : k ∈ rest) : U k = S k := by
      refine hframe k ?_ ?_
      · intro he
        subst k
        exact hnot hk
      · intro he
        subst k
        exact hRest.not_mem_rev hk
    have htime : seriesTime U rest = seriesTime S rest := by
      unfold seriesTime
      rw [List.map_congr_left (fun k hk => by rw [hAgree k hk])]
    have hbits : seriesBits U rest = seriesBits S rest := by
      unfold seriesBits
      apply List.flatMap_congr
      intro k hk
      rw [hAgree k hk]
    rw [htime] at hr
    rw [hbits] at ht
    simp only [List.map_id] at hrev
    refine ⟨w,T,((hu.le le_rfl).trans hr).mono (by rfl),?_,?_,?_⟩
    · rw [ht,hrev]
      simp only [seriesBits,List.flatMap_cons,List.reverse_append,List.append_assoc]
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hm
      · exact (hTail _ ha hnot).trans hU
      · exact hDone _ hm
    · intro k hv hk
      have hka : k ≠ a := fun he => hk (List.mem_cons.mpr (Or.inl he))
      have hkr : k ∉ rest := fun hm => hk (List.mem_cons_of_mem _ hm)
      exact (hTail k hv hkr).trans (hframe k hka hv)

end Cslib.Complexity.PolynomialEncoding
