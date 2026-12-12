/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Recovering a state transition from fixed-size pool outputs -/

@[expose] public section
namespace PoolImage
open Finset

/-- **A fixed-size pool reports the distinct successor states without any assignment to sources.**
The pool itself is named, so readings can be compared at the same source subset.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies transition tables. The observation is local. Defined here. -/
def Same {Q C : Type*} [DecidableEq C] (k : Nat) (f g : Q → C) :=
  ∀ S : Finset Q,S.card=k → S.image f=S.image g

/-- **All indistinguishable transitions agree on every fiber whose complement can supply a pool.**
Let the state set $Q$ be finite and $1 \le k \le |Q|$.
For an output missing from even one report, the union of the avoiding pools recovers
its full complementary fiber. Outputs in every report have strictly fewer than the
pool size many nonsources. The transition is uniquely identified exactly when at
most one output is always reported: with two such outputs, exchanging their names
changes the transition but no report. In particular uniqueness is automatic when
two fibers of the required minimum size cannot fit among the states.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
deterministic successors. The inverse classification is local. Proved here. -/
theorem recover {Q C : Type*} [Fintype Q] [DecidableEq C]
    (k : Nat) (pos : 0 < k) (fit : k ≤ Fintype.card Q) (f : Q → C) :
    let miss := fun (g : Q → C) c => univ.filter (fun i => g i ≠ c)
    let hidden := fun c => (miss f c).card<k
    (∀ g,Same k f g ↔ ∀ c,miss f c=miss g c ∨ (hidden c ∧ (miss g c).card<k)) ∧
      ((∀ g,Same k f g → f=g) ↔ ∀ c d,hidden c → hidden d → c=d) ∧
      (Fintype.card Q < 2*(Fintype.card Q-k+1) → ∀ g,Same k f g → f=g) := by
  classical
  intro miss hidden
  have omit' (g : Q → C) c (U : Finset Q) : c ∉ U.image g ↔ U ⊆ miss g c := by
    simp only [miss,mem_image,subset_iff,mem_filter,mem_univ,true_and]; grind
  have inverse {X Y : Finset Q} (h : ∀ U : Finset Q,U.card=k → (U ⊆ X ↔ U ⊆ Y))
      (big : k ≤ X.card) : X=Y := by
    have sub {A B : Finset Q} (ok : ∀ U : Finset Q,U.card=k → U ⊆ A → U ⊆ B) (size : k ≤ A.card) :
        A ⊆ B := by
      intro a m; obtain ⟨U,inc,ua,card⟩ := exists_subsuperset_card_eq (s:={a}) (t:=A) (n:=k)
        (singleton_subset_iff.mpr m) (by simp; omega) size
      exact ok U card ua (inc (mem_singleton_self _))
    have xy := sub (fun U e => (h U e).1) big
    exact subset_antisymm xy (sub (fun U e => (h U e).2) (big.trans (card_le_card xy)))
  have classify g : Same k f g ↔ ∀ c,miss f c=miss g c ∨ (hidden c ∧ (miss g c).card<k) := by
    constructor
    · intro eq c
      have h U (n : U.card=k) : U ⊆ miss f c ↔ U ⊆ miss g c := by rw [←omit',←omit',eq U n]
      by_cases l : k ≤ (miss f c).card; · exact Or.inl (inverse h l)
      by_cases r : k ≤ (miss g c).card; · exact Or.inl (inverse (fun U n => (h U n).symm) r).symm
      exact Or.inr ⟨by dsimp [hidden]; omega,by omega⟩
    · intro all' U n; ext c; apply not_iff_not.mp; rw [omit',omit']; rcases all' c with e|⟨l,r⟩
      · rw [e]
      · exact ⟨fun s => by have := card_le_card s; dsimp [hidden] at l; omega,
          fun s => by have := card_le_card s; omega⟩
  have unique (one : ∀ c d,hidden c → hidden d → c=d) (g) (eq : Same k f g) : f=g := by
    funext i; by_contra ne; have bad {c} (l : f i=c ∨ g i=c) : hidden c := by
      rcases (classify _).1 eq c with e|skip
      · have h := Finset.ext_iff.mp e i; simp only [miss,mem_filter,mem_univ,true_and] at h
        rcases l with l|l <;> grind
      · exact skip.1
    exact ne (one _ _ (bad (Or.inl rfl)) (bad (Or.inr rfl)))
  have some' c (m : hidden c) : ∃ i,f i=c := by
    by_contra! none; have e : miss f c=univ := by ext i; simp [miss,none]
    dsimp [hidden] at m; rw [e,card_univ] at m; omega
  refine ⟨classify,⟨?_,unique⟩,?_⟩
  · intro identify c d hc hd; by_contra ne; let g := (Equiv.swap c d) ∘ f
    have m : ∀ z,miss g z=miss f (Equiv.swap c d z) := by
      intro z; ext i; simp [miss,g,Equiv.swap_apply_def]; grind
    have same : Same k f g := (classify _).2 (by
      intro z; rw [m]; by_cases l : z=c
      · subst z; rw [Equiv.swap_apply_left]; exact Or.inr ⟨hc,hd⟩
      · by_cases r : z=d
        · subst z; rw [Equiv.swap_apply_right]; exact Or.inr ⟨hd,hc⟩
        · rw [Equiv.swap_apply_of_ne_of_ne l r]; exact Or.inl rfl)
    obtain ⟨i,h⟩ := some' c hc; have e := congrFun (identify _ same) i; simp [g,h,ne] at e
  · intro bound; apply unique; intro c d hc hd; by_contra ne
    have cover : miss f c ∪ miss f d=univ := by ext i; simp [miss]; grind
    have le := card_union_le (miss f c) (miss f d); rw [cover,card_univ] at le
    dsimp [hidden] at hc hd; omega

/-- **The state-count bound is sharp already for two possible successor labels.**
Let the state set $Q$ be finite and $1 \le k \le |Q|$.
When two always-reported labels can coexist, split the states into two sufficiently
large fibers and exchange the two labels. Otherwise every transition is recovered.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic transitions. The sharp pool threshold is local. Proved here. -/
theorem threshold {Q : Type*} [Fintype Q] (k : Nat) (pos : 0 < k) (fit : k ≤ Fintype.card Q) :
    (∀ f g : Q → Bool,Same k f g → f=g) ↔ Fintype.card Q < 2*(Fintype.card Q-k+1) := by
  classical
  constructor
  · intro all'; by_contra! large
    let n := Fintype.card Q
    obtain ⟨S,_,sz⟩ := exists_subset_card_eq (s:=(univ : Finset Q)) (n:=n-k+1)
      (by rw [card_univ]; dsimp [n]; omega)
    let f := fun x => decide (x ∈ S)
    have hidden := (recover k pos fit f).2.1.mp (all' f)
    have l : (univ.filter (fun x => f x ≠ false))=S := by ext; simp [f]
    have r : (univ.filter (fun x => f x ≠ true))=Sᶜ := by ext; simp [f]
    have eq := hidden false true (by dsimp only; rw [l,sz]; dsimp [n]; omega)
      (by dsimp only; rw [r,card_compl,sz]; dsimp [n]; omega)
    cases eq
  · intro h f; exact (recover k pos fit f).2.2 h

end PoolImage
