/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Fixed-population calibration of the final states of a word machine -/

@[expose] public section
namespace FinalBudget
open Finset

/-- **The final-set risk charges the total weight of labelled words whose verdict is wrong.**
The machine's transitions and start are fixed; its original final set is replaced.
Each sample index carries a word, a target bit and a nonnegative integral weight.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word evaluation and accepting states, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
specifies deterministic word acceptance. Defined here. -/
def risk {A Q J : Type*} [DecidableEq Q] [Fintype J] (M : DFA A Q) (w : J → List A)
    (y : J → Bool) (p : J → Nat) (F : Finset Q) : Int :=
  ∑ j,if decide (M.eval (w j) ∈ F)=y j then 0 else (p j : Int)

/-- **A state's gain is the weight of positive observations there minus the negative weight.**
A state not reached by the sample has gain zero.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word evaluation and accepting states, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the final state of a run. Defined here. -/
def gain {A Q J : Type*} [DecidableEq Q] [Fintype J] (M : DFA A Q) (w : J → List A)
    (y : J → Bool) (p : J → Nat) (q : Q) : Int :=
  ∑ j,if M.eval (w j)=q then (if y j then (p j : Int) else -(p j : Int)) else 0

/-- **A gain threshold characterizes all best final sets of the required cardinality.**
For $k$ at most the finite state population, every state above the threshold is mandatory,
every state below is forbidden, and the other slots may be filled arbitrarily among the
tied states. Their binomial count includes states never reached by an observation and
the degenerate sizes zero and the full population. Optimality means least weighted error.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word evaluation and accepting states, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
deterministic word runs and final states. Proved here. -/
theorem cutoff {A Q J : Type*} [Fintype Q] [DecidableEq Q] [Fintype J] (M : DFA A Q)
    (w : J → List A) (y : J → Bool) (p : J → Nat) (k : Nat) (room : k ≤ Fintype.card Q) :
    let G := gain M w y p; let R := risk M w y p
    let sets := (univ : Finset Q).powersetCard k
    let best := fun F : Finset Q => ∀ T ∈ sets,R F≤R T
    ∃ t : Int,let H := univ.filter (fun q => t<G q); let E := univ.filter (fun q => G q=t)
      H.card≤k ∧ k≤H.card+E.card ∧ (∀ F ∈ sets,best F ↔ H ⊆ F ∧ F ⊆ H ∪ E) ∧
      ∃ O : Finset (Finset Q),(∀ T,T ∈ O ↔ T ∈ sets ∧ best T) ∧
        O.card=E.card.choose (k-H.card) := by
  classical
  intro G R sets best
  have law (F : Finset Q) : R F+(∑ q ∈ F,G q)=R ∅ := by
    unfold G gain; rw [sum_comm]; unfold R risk; rw [←sum_add_distrib]; apply sum_congr rfl
    intro j _; by_cases m : M.eval (w j) ∈ F <;> cases h : y j <;> simp [m]
  have mem (F : Finset Q) : F ∈ sets ↔ F.card=k := by simp [sets]
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq (s:=(univ : Finset Q)) (by simpa using room)
  obtain ⟨F,fm,low⟩ := exists_min_image sets R ⟨S,(mem _).2 sz⟩
  have order (i) (im : i ∈ F) (j) (jm : j ∉ F) : G j≤G i := by
    let T := insert j (F.erase i); have absent : j ∉ F.erase i := fun h => jm (mem_erase.mp h).2
    have tc : T.card=F.card := by simp [T,card_insert_of_notMem absent,card_erase_of_mem im];
                                  have := card_pos.mpr (show F.Nonempty from ⟨i,im⟩); omega
    have a := law F; have b := law T; have c := low T ((mem _).2 (tc.trans ((mem _).1 fm)))
    have add := add_sum_erase F G im; change R F≤R (insert j (F.erase i)) at c
    simp only [T,sum_insert absent] at b; omega
  obtain ⟨t,above,below⟩ : ∃ t : Int,(∀ i ∈ F,t≤G i) ∧ ∀ j ∉ F,G j≤t := by
    by_cases ne : F.Nonempty
    · obtain ⟨i,im,z⟩ := exists_min_image F G ne; exact ⟨G i,z,fun j jm => order _ im j jm⟩
    · obtain ⟨j,_,z⟩ := exists_max_image univ G ⟨M.start,mem_univ _⟩
      exact ⟨G j,fun i im => (ne ⟨i,im⟩).elim,fun i _ => z i (mem_univ _)⟩
  let H := univ.filter (fun q => t<G q); let E := univ.filter (fun q => G q=t)
  have sep : Disjoint H E := by apply disjoint_left.mpr; simp [H,E]; omega
  have bx (T : Finset Q) : H ⊆ T ∧ T ⊆ H ∪ E ↔
      ∀ i : Q,(if i ∈ T then G i-t else 0)=max 0 (G i-t) := by
    simp only [H,E,subset_iff,mem_filter,mem_univ,true_and,mem_union]; constructor
    · rintro ⟨hi,lo⟩ i; by_cases m : i ∈ T <;> simp [m] <;> grind
    · intro eq; constructor
      · intro i lt; have h := eq i; by_contra no; simp [no] at h; omega
      · intro i im; have h := eq i; simp [im] at h; omega
  have baseBox : H ⊆ F ∧ F ⊆ H ∪ E := by
    constructor
    · intro i im; by_contra notm; have hi := (mem_filter.mp im).2; have lo := below i notm; omega
    · intro i im; have lo := above i im; simp [H,E]; omega
  have adj (T : Finset Q) (tm : T ∈ sets) : (∑ i : Q,if i ∈ T then G i-t else 0)=
      (∑ i ∈ T,G i)-(k : Int)*t := by
    rw [←sum_filter]; simp [sum_sub_distrib,(mem T).1 tm]
  have cmp (T : Finset Q) (tm : T ∈ sets) : best T ↔ H ⊆ T ∧ T ⊆ H ∪ E := by
    have tr := law T; have fr := law F; have ta := adj T tm; have fa := adj F fm
    rw [sum_congr rfl (fun i _ => (bx F).1 baseBox i)] at fa
    have le (i : Q) : (if i ∈ T then G i-t else 0)≤max 0 (G i-t) := by split_ifs <;> omega
    constructor
    · intro win; have wr := win F fm; have l := low T tm
      apply (bx T).2; intro i
      exact (sum_eq_sum_iff_of_le (fun i _ => le i)).1 (by omega) i (mem_univ _)
    · intro box U um; rw [sum_congr rfl (fun i _ => (bx T).1 box i)] at ta
      have l := low U um; omega
  refine ⟨t,(mem F).1 fm ▸ card_le_card baseBox.1,?_,cmp,?_⟩
  · have l := card_le_card baseBox.2; rw [card_union_of_disjoint sep,(mem F).1 fm] at l; exact l
  · let opts := (E.powersetCard (k-H.card)).image (fun U => H ∪ U)
    refine ⟨opts,?_,?_⟩
    · intro T; constructor
      · intro tm; obtain ⟨U,um,rfl⟩ := mem_image.mp tm
        obtain ⟨ue,uc⟩ := mem_powersetCard.mp um; have dis := sep.mono_right ue
        change U.card=k-H.card at uc
        have fsize := (mem F).1 fm; have hc := card_le_card baseBox.1
        have valid : H ∪ U ∈ sets := (mem _).2 (by rw [card_union_of_disjoint dis,uc]; omega)
        exact ⟨valid,(cmp _ valid).2 ⟨subset_union_left,union_subset_union_right ue⟩⟩
      · rintro ⟨sz,bt⟩; obtain ⟨ht,th⟩ := (cmp _ sz).1 bt; refine mem_image.mpr ⟨T \ H,?_,?_⟩
        · apply mem_powersetCard.mpr; constructor
          · intro i im
            exact (mem_union.mp (th (mem_sdiff.mp im).1)).resolve_left (mem_sdiff.mp im).2
          · rw [card_sdiff_of_subset ht,(mem _).1 sz]
        · ext; simp; grind
    · dsimp [opts]; rw [card_image_of_injOn,card_powersetCard]
      intro U um V vm eq
      have ue := (mem_powersetCard.mp um).1; have ve := (mem_powersetCard.mp vm).1
      have dis := disjoint_left.mp sep; ext i; have h := Finset.ext_iff.mp eq i; simp at h; grind

end FinalBudget
