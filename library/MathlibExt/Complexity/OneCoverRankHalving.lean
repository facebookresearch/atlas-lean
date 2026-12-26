/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Deterministic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Matrix Module Submodule Protocol

private lemma stripe {X Y : Type} [Finite X] [Fintype Y] (M : Matrix X Y ℝ)
    (A : Finset X) (B : Finset Y) (zero : ∀ x ∈ A, ∀ y ∈ B, M x y = 0) :
    (M.submatrix (Subtype.val : A → X) id).rank +
      (M.submatrix id (Subtype.val : B → Y)).rank ≤ M.rank := by
  classical
  let E := span ℝ (Set.range M.col)
  let proj : E →ₗ[ℝ] (A → ℝ) := (LinearMap.funLeft ℝ ℝ (Subtype.val : A → X)).comp E.subtype
  have image : LinearMap.range proj =
      span ℝ (Set.range (M.submatrix (Subtype.val : A → X) id).col) := by
    rw [show LinearMap.range proj = _ from LinearMap.range_comp _ _,E.range_subtype]
    simp only [E,map_span, ← Set.range_comp]; rfl
  have sub : span ℝ (Set.range (M.submatrix id (Subtype.val : B → Y)).col) ≤
      (LinearMap.ker proj).map E.subtype := by
    apply span_le.mpr; rintro v ⟨j,rfl⟩; let e : E := ⟨M.col j,subset_span ⟨j,rfl⟩⟩
    refine ⟨e,?_,rfl⟩; apply LinearMap.mem_ker.mpr; funext i; exact zero i i.property j j.property
  have le := (Submodule.finrank_mono sub).trans (Submodule.finrank_map_le E.subtype _)
  rw [← finrank_span_range_col (M.submatrix (Subtype.val : A → X) id),
    ← finrank_span_range_col (M.submatrix id (Subtype.val : B → Y)),
    ← finrank_span_range_col M, ← image]
  exact (Nat.add_le_add_left le _).trans_eq proj.finrank_range_add_finrank_ker

private def restrictP {X Y X' Y' : Type} (a : X' → X) (b : Y' → Y) : Protocol X Y → Protocol X' Y'
  | .output v => .output v
  | .alice q L R => .alice (q ∘ a) (restrictP a b L) (restrictP a b R)
  | .bob q L R => .bob (q ∘ b) (restrictP a b L) (restrictP a b R)
private lemma lift_eval {X Y X' Y' : Type} (a : X' → X) (b : Y' → Y) (P : Protocol X Y) (x y) :
    (restrictP a b P).eval x y = P.eval (a x) (b y) := by induction P <;> simp_all [restrictP,eval]
private lemma lift_depth {X Y X' Y' : Type} (a : X' → X) (b : Y' → Y) (P : Protocol X Y) :
    (restrictP a b P).depth = P.depth := by induction P <;> simp_all [restrictP,depth]
private def swapP {X Y : Type} : Protocol X Y → Protocol Y X
  | .output v => .output v
  | .alice q L R => .bob q (swapP L) (swapP R)
  | .bob q L R => .alice q (swapP L) (swapP R)
private lemma swap_eval {X Y : Type} (P : Protocol X Y) (x y) :
    (swapP P).eval x y = P.eval y x := by
  induction P <;> simp_all [swapP,eval]
private lemma swap_depth {X Y : Type} (P : Protocol X Y) : (swapP P).depth = P.depth := by
  induction P <;> simp_all [swapP,depth]
private lemma transmit {X Y I : Type} [Fintype I] [Nonempty I] (h : ℕ)
    (size : Fintype.card I ≤ 2 ^ h)
    (a : X → I) (b : Y → I) (next : I → I → Protocol X Y) (c : ℕ)
    (dep : ∀ i j, (next i j).depth ≤ c) :
    ∃ P : Protocol X Y, P.depth ≤ 2*h+c ∧ ∀ x y, P.eval x y = (next (a x) (b y)).eval x y := by
  classical
  obtain ⟨enc⟩ : Nonempty (I ↪ (Fin h → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using size)
  let dec := Function.invFun enc
  have left i : dec (enc i) = i := Function.leftInverse_invFun enc.injective i
  let reply (i) := swapP (aliceSends h (fun y => enc (b y)) (fun z => swapP (next i (dec z))))
  refine ⟨aliceSends h (fun x => enc (a x)) (fun z => reply (dec z)),?_,?_⟩
  · apply (depth_aliceSends_le h _ _ (d := h+c) ?_).trans (by omega)
    intro z; dsimp only [reply]; rw [swap_depth]; apply depth_aliceSends_le; intro w
    rw [swap_depth]; exact dep _ _
  · intro x y; simp [reply,eval_aliceSends,swap_eval,left]

private lemma build {r e : ℕ} (words : r + 1 ≤ 2 ^ e) (d : ℕ) {X Y : Type} [Finite X] [Fintype Y]
    (f : X → Y → Bool) (A : Fin r → Finset X) (B : Fin r → Finset Y)
    (cov : ∀ x y, f x y = true ↔ ∃ i, x ∈ A i ∧ y ∈ B i)
    (rank : (commMatrix ℝ (fun x y => !(f x y))).rank < 2 ^ d) :
    ∃ P : Protocol X Y, P.Computes f ∧ P.depth ≤ d*(2*e) := by
  classical
  induction d generalizing X Y with
  | zero =>
    let M := commMatrix ℝ (fun x y => !(f x y))
    have h0 : M.rank = 0 := by change M.rank < 1 at rank; omega
    rw [← M.finrank_span_range_col] at h0
    have z : span ℝ (Set.range M.col) = ⊥ := Submodule.finrank_eq_zero.mp h0
    refine ⟨.output true,?_,by simp [depth]⟩; intro x y
    have hy : M.col y ∈ span ℝ (Set.range M.col) := subset_span ⟨y,rfl⟩
    rw [z,Submodule.mem_bot] at hy; have v := congrFun hy x
    cases h : f x y <;> simp [commMatrix,M,h,eval,Matrix.col] at v ⊢
  | succ d ih =>
    let M := commMatrix ℝ (fun x y => !(f x y))
    let left (i : Fin r) := (M.submatrix (Subtype.val : A i → X) id).rank < 2^d
    have right (i) (h : ¬left i) : (M.submatrix id (Subtype.val : B i → Y)).rank < 2^d := by
      have le := stripe M (A i) (B i) (fun x hx y hy => by
        simp [M,commMatrix,(cov x y).mpr ⟨i,hx,hy⟩])
      change M.rank < 2^(d+1) at rank; dsimp [left] at h; rw [pow_succ] at rank; omega
    let ar (x : X) := if h : ∃ i, left i ∧ x ∈ A i then some h.choose else none
    let br (y : Y) := if h : ∃ i, ¬left i ∧ y ∈ B i then some h.choose else none
    have row (i) : ∃ P : Protocol X Y, P.depth ≤ d*(2*e) ∧
        (left i → ∀ x ∈ A i, ∀ y, P.eval x y = f x y) := by
      by_cases l : left i
      · by_cases non : (A i).Nonempty
        · let R (j : Fin r) := univ.filter fun x : A i => x.val ∈ A j
          obtain ⟨Q,ok,dep⟩ := ih (fun (x : A i) y => f x y) R B
            (by intro x y; simpa [R] using cov x y) l
          let back (x : X) : A i := if h : x ∈ A i then ⟨x,h⟩ else ⟨non.choose,non.choose_spec⟩
          refine ⟨restrictP back id Q,by simpa only [lift_depth] using dep,?_⟩
          intro _ x hx y; rw [lift_eval,ok]; simp [back,hx]
        · exact ⟨.output false,by simp [depth],fun _ x hx => (non ⟨x,hx⟩).elim⟩
      · exact ⟨.output false,by simp [depth],fun h => (l h).elim⟩
    have col (i) : ∃ P : Protocol X Y, P.depth ≤ d*(2*e) ∧
        (¬left i → ∀ y ∈ B i, ∀ x, P.eval x y = f x y) := by
      by_cases l : left i
      · exact ⟨.output false,by simp [depth],fun h => (h l).elim⟩
      · by_cases non : (B i).Nonempty
        · let D (j : Fin r) := univ.filter fun y : B i => y.val ∈ B j
          obtain ⟨Q,ok,dep⟩ := ih (fun x (y : B i) => f x y) A D
            (by intro x y; simpa [D] using cov x y) (right i l)
          let back (y : Y) : B i := if h : y ∈ B i then ⟨y,h⟩ else ⟨non.choose,non.choose_spec⟩
          refine ⟨restrictP id back Q,by simpa only [lift_depth] using dep,?_⟩
          intro _ y hy x; rw [lift_eval,ok]; simp [back,hy]
        · exact ⟨.output false,by simp [depth],fun _ y hy => (non ⟨y,hy⟩).elim⟩
    choose P dp vp using row
    choose Q dq vq using col
    let next : Option (Fin r) → Option (Fin r) → Protocol X Y
      | some i,_ => P i
      | none,some i => Q i
      | none,none => .output false
    obtain ⟨T,dep,ev⟩ := transmit e (I := Option (Fin r)) (by simpa using words) ar br next _ (by
      intro i j; cases i with
      | some i => exact dp i
      | none => cases j with
                | some j => exact dq j
                | none => simp [next,depth])
    refine ⟨T,?_,dep.trans_eq (by ring)⟩; intro x y; rw [ev]; dsimp only [ar,br]
    split <;> rename_i h
    · exact vp _ h.choose_spec.1 _ h.choose_spec.2 _
    · split <;> rename_i h'
      · exact vq _ h'.choose_spec.1 _ h'.choose_spec.2 _
      · change false = f x y; by_contra ne
        obtain ⟨i,hi,hj⟩ := (cov x y).mp (by cases q : f x y <;> simp_all)
        by_cases l : left i
        · exact h ⟨i,l,hi⟩
        · exact h' ⟨i,l,hj⟩

/-- **Communication from a one-cover and rank.** Let a Boolean function on finite row and
column sets be true exactly on the union of $r$ rectangles (a rectangle is a product of a row
subset and a column subset). Let $R$ be the real rank of the zero-one matrix indicating its
false entries. If $r+1\le2^e$ and $R<2^d$, there is an exact deterministic two-party protocol
of worst-case depth at most $2ed$ bits. Since complementing a Boolean matrix changes rank by
at most one, the same conclusion holds if the original matrix has rank plus one below $2^d$.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644) (not read; unverified).
The statement and proof here are this formalization’s own. -/
theorem one_cover_rank_protocol {r e d : ℕ} {X Y : Type} [Finite X] [Fintype Y]
    (f : X → Y → Bool) (A : Fin r → Finset X) (B : Fin r → Finset Y)
    (cov : ∀ x y, f x y = true ↔ ∃ i, x ∈ A i ∧ y ∈ B i) (words : r + 1 ≤ 2 ^ e)
    (limit : (commMatrix ℝ (fun x y => !(f x y))).rank < 2 ^ d ∨
      (commMatrix ℝ f).rank + 1 < 2 ^ d) :
    ∃ P : Protocol X Y, P.Computes f ∧ P.depth ≤ d * (2 * e) := by
  apply build words d f A B cov
  rcases limit with h|h
  · exact h
  classical
  let V := span ℝ (Set.range (commMatrix ℝ f).col)
  let J := span ℝ ({(fun _ : X => (1:ℝ))} : Set (X → ℝ))
  have one : finrank ℝ J ≤ 1 := (finrank_span_le_card _).trans (by simp)
  have sub : span ℝ (Set.range (commMatrix ℝ (fun x y => !(f x y))).col) ≤ V ⊔ J := by
    apply span_le.mpr; rintro _ ⟨j,rfl⟩
    have eq : (commMatrix ℝ (fun x y => !(f x y))).col j =
        (fun _ => (1:ℝ)) - (commMatrix ℝ f).col j := by
      funext x; cases h : f x j <;> simp [commMatrix,Matrix.col,h]
    rw [eq]; apply sub_mem
    · exact Submodule.mem_sup_right (subset_span (Set.mem_singleton _))
    · exact Submodule.mem_sup_left (subset_span ⟨j,rfl⟩)
  rw [← (commMatrix ℝ (fun x y => !(f x y))).finrank_span_range_col]
  rw [← (commMatrix ℝ f).finrank_span_range_col] at h
  have := V.finrank_sup_add_finrank_inf_eq J
  have bound : finrank ℝ ↥(V ⊔ J) ≤ finrank ℝ V + 1 := by omega
  exact ((Submodule.finrank_mono sub).trans bound).trans_lt h

end MathlibExt.Computability.CommunicationComplexity
