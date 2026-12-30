/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.TrackedRows

public import MathlibExt.Combinatorics.FourFiveColouring.TwinSquareLink
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! A target square and a second square using its two live siblings. The third slot of
the target triple is old. The required old set has size two or three, never four. -/

@[expose] public section

namespace FourFiveColouring

namespace SiblingHistory

open Finset FiniteNibble MarkedTriangleIncidence AlternatingSquare DuplicateDiagrams

/-- **Data of a sibling-history diagram.** A sibling row is a distinguished label $b$, a rooted
companion set $P$, and a potential original square $S$, without imposing the incidence conditions
yet.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
abbrev Row (E : Type*) := E × Finset E × Finset E

/-- **Labels charged to the old history.** For $(b,P,S)$ the old set is $\{b\}\cup(S\setminus P)$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def oldSet {E : Type*} [DecidableEq E] (z : Row E) := insert z.1 (z.2.2 \ z.2.1)

/-- **Admissible sibling-history diagrams.** Require $P$ to be a triple at the root, $S$ an
original square, $b\in P$, $P\setminus\{b\}\subseteq S$, and $|\{b\}\cup(S\setminus P)|=k$. Every
member of $S\setminus P$ must have support disjoint from the root.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable def rows {V C : Type*} [DecidableEq V] [DecidableEq C] (B : Finset (Label V C))
    (e : Label V C) (k : ℕ) : Finset (Row (Label V C)) := by
  classical
  let F := triples (system B) e
  exact ((F ×ˢ system B).biUnion fun p => p.1.image fun u => (u,p)).filter fun z =>
    z.2.1.erase z.1 ⊆ z.2.2 ∧ (oldSet z).card = k ∧
    ∀ h ∈ z.2.2 \ z.2.1, Disjoint ((chart V C).support e) ((chart V C).support h)

/-- **Characterizing sibling-history rows.** Membership is equivalent to the rooted-triple and
square requirements on $P,S$, incidence $b\in P$, containment $P\setminus\{b\}\subseteq S$, an old
set of size $k$, and support disjointness from the root for every member of $S\setminus P$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem mem_rows {V C : Type*} [DecidableEq V] [DecidableEq C] {B : Finset (Label V C)}
    {e : Label V C} {k : ℕ} {z : Row (Label V C)} : z ∈ rows B e k ↔
    z.2.1 ∈ triples (system B) e ∧ z.2.2 ∈ system B ∧ z.1 ∈ z.2.1 ∧ z.2.1.erase z.1 ⊆ z.2.2 ∧
    (oldSet z).card = k ∧
      ∀ h ∈ z.2.2 \ z.2.1, Disjoint ((chart V C).support e) ((chart V C).support h) := by
  classical
  rcases z with ⟨u,R,S⟩
  simp [rows,and_assoc,and_comm,and_left_comm]

private def degree (n j : ℕ) :=
  if j = 4 then 1 else SquareCodegrees.constant * n ^ SquareCodegrees.exponent j

private theorem initial {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B : Finset (Label V C)) (hk : Fintype.card C ≤ Fintype.card V) (hn : 0 < Fintype.card V)
    (T : Finset (Label V C)) (ht : 1 ≤ T.card) (h₄ : T.card ≤ 4) :
    (link (system B) T).card ≤ degree (Fintype.card V) T.card := by
  classical
  by_cases h : T.card = 4
  · have sub : link (system B) T ⊆ {T} := by
      intro S hs
      obtain ⟨hS,hsub⟩ := mem_filter.mp hs
      exact mem_singleton.mpr
        (eq_of_subset_of_card_le hsub (by rw [AlternatingSquare.uniform B hS,h])).symm
    exact (card_le_card sub).trans_eq (by simp [degree,h])
  · simpa only [degree,ite_eq_right h,SquareCodegrees.constant] using
      SquareCodegrees.pinned_squares B T hk hn ht (by omega)

-- First enumerate a marked triple (u,R). If u is fixed, only its link is enumerated.
private def first {E : Type*} [DecidableEq E] (F : Finset (Finset E)) (P : Finset E) :=
  (link F P).biUnion fun R => (R.filter (fun u => P ⊆ {u})).image fun u => (u,R)

private theorem first_card {E : Type*} [DecidableEq E] (F : Finset (Finset E)) (P : Finset E)
    (hf : ∀ R ∈ F, R.card = 3) : (first F P).card ≤ (link F P).card * 3 :=
  card_biUnion_le_card_mul _ _ 3 fun R h => card_image_le.trans
    ((card_filter_le ..).trans_eq (hf R (mem_filter.mp h).1))

private def firstPins {E : Type*} [DecidableEq E] (R : Finset E) (u : E) (k : ℕ) :=
  if k = 2 then R else R.erase u

private def forward {E : Type*} [DecidableEq E] (F A : Finset (Finset E)) (T P : Finset E)
    (k l : ℕ) := (first F P).biUnion fun z =>
  let S := firstPins z.2 z.1 k ∪ (T \ P)
  if S.card = l then (link A S).image (fun S => (z.1,z.2,S)) else ∅

private theorem forward_card {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B : Finset (Label V C)) (e : Label V C) (T P : Finset (Label V C)) (k l : ℕ)
    (hk : Fintype.card C ≤ Fintype.card V) (hn : 0 < Fintype.card V) (hl₀ : 1 ≤ l) (hl₁ : l ≤ 4) :
    (forward (triples (system B) e) (system B) T P k l).card ≤
      3 * SquareCodegrees.linkProfile (Fintype.card V) P.card * degree (Fintype.card V) l := by
  let F := triples (system B) e
  have h := (first_card F P (triples_uniform _ (fun _ h => AlternatingSquare.uniform B h) e)).trans
    (Nat.mul_le_mul_right _ (SquareCodegrees.rooted_profile B hk hn e P))
  refine (card_biUnion_le_card_mul _ _ (degree (Fintype.card V) l) ?_).trans
    ((Nat.mul_le_mul_right _ h).trans_eq (by ring))
  rintro ⟨u,R⟩ _
  dsimp only
  split
  · rename_i heq
    exact card_image_le.trans ((initial B hk hn _ (by omega) (by omega)).trans_eq (congrArg _ heq))
  · simp

private theorem mem_forward {E : Type*} [DecidableEq E] (F A : Finset (Finset E))
    {R S T : Finset E} {u : E} {k : ℕ} (hk : k = 2 ∨ k = 3) (hR : R ∈ F) (hS : S ∈ A)
    (hr : R.card = 3) (hs : S.card = 4) (hu : u ∈ R) (hsub : R.erase u ⊆ S)
    (hsize : (oldSet (u, R, S)).card = k) (hT : T ⊆ oldSet (u, R, S)) :
    let P := T ∩ {u}
    (u, R, S) ∈ forward F A T P k ((5 - k) + (T.card - P.card)) := by
  intro P
  have hPT : P ⊆ T := inter_subset_left
  have hPu : P ⊆ {u} := inter_subset_right
  have hun : u ∉ S \ R := fun h => (mem_sdiff.mp h).2 hu
  have hcnt : (S \ R).card + 1 = k := (card_insert_of_notMem hun).symm.trans hsize
  have hneq {x : E} (hx : x ∈ T \ P) : x ≠ u := fun eq =>
    (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,mem_singleton.mpr eq⟩)
  have exc : T \ P ⊆ S \ R := fun x hx =>
    (mem_insert.mp (hT (mem_sdiff.mp hx).1)).resolve_left (hneq hx)
  have hpins : firstPins R u k ⊆ S ∧ firstPins R u k ⊆ R ∧ (firstPins R u k).card = 5 - k := by
    rcases hk with rfl | rfl
    · have hi := card_sdiff_add_card_inter S R
      have hsr : S ∩ R = R := eq_of_subset_of_card_le inter_subset_right (by omega)
      have subR : R ⊆ S := hsr ▸ inter_subset_left
      exact ⟨subR,Subset.rfl,hr⟩
    · exact ⟨hsub,erase_subset ..,(card_erase_of_mem hu).trans (by rw [hr])⟩
  have hd : Disjoint (firstPins R u k) (T \ P) := disjoint_left.mpr fun _ hx ht =>
    (mem_sdiff.mp (exc ht)).2 (hpins.2.1 hx)
  have hc := card_union_of_disjoint hd
  rw [hpins.2.2,card_sdiff_of_subset hPT] at hc
  have hf : (u,R) ∈ first F P := by
    unfold first
    refine mem_biUnion.mpr ⟨R,mem_filter.mpr ⟨hR,hPu.trans (singleton_subset_iff.mpr hu)⟩,?_⟩
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,hPu⟩,rfl⟩
  unfold forward
  apply mem_biUnion.mpr ⟨(u,R),hf,?_⟩
  dsimp only
  rw [ite_eq_left hc]
  exact mem_image.mpr ⟨S,mem_filter.mpr ⟨hS,union_subset hpins.1 (exc.trans sdiff_subset)⟩,rfl⟩

private def good {E : Type*} (T : Finset E) (k : ℕ) :=
  T.powerset.filter fun P => P.card ≤ 1 ∧ T.card - P.card ≤ k - 1 ∧ (P.Nonempty ∨ T.card ≠ k - 1)

-- All but one pinning pattern can be counted by starting with the first square.
private theorem regular {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B : Finset (Label V C)) (e : Label V C) (T : Finset (Label V C)) (k : ℕ)
    (hk : Fintype.card C ≤ Fintype.card V) (hn : 0 < Fintype.card V) (h2 : 2 ≤ k) (h3 : k ≤ 3)
    (ht : T.card ≤ k) :
    ((good T k).biUnion fun P => forward (triples (system B) e) (system B) T P k
      (5 - k + (T.card - P.card))).card ≤
        24 * SquareCodegrees.constant ^ 2 * Fintype.card V ^ (3 * (k + 2 - T.card) - 1) := by
  let n := Fintype.card V
  let L := SquareCodegrees.constant
  have count : (good T k).card ≤ 8 := by
    refine (card_filter_le ..).trans ?_
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show T.card ≤ 3 by omega)
  apply (card_biUnion_le_card_mul _ _ (3 * L^2 * n ^ (3 * (k + 2 - T.card) - 1)) ?_).trans
    ((Nat.mul_le_mul_right _ count).trans_eq (by dsimp [L,n]; ring))
  intro P hP
  obtain ⟨hsub,hp,hd,hgood⟩ := mem_filter.mp hP
  have ple := card_le_card (mem_powerset.mp hsub)
  let l := 5 - k + (T.card - P.card)
  have hl : 2 ≤ l ∧ l ≤ 4 := by dsimp [l]; omega
  have h := forward_card B e T P k l hk hn (by omega) hl.2
  apply h.trans
  let a := 9 - 4 * P.card
  let b := if l = 4 then 0 else if l = 3 then 2 else 5
  have ha : SquareCodegrees.linkProfile n P.card = L * n ^ a := by
    rcases (show P.card = 0 ∨ P.card = 1 by omega) with hh | hh <;> dsimp [a] <;> rw [hh] <;> rfl
  have hb : degree n l ≤ L * n ^ b := by
    rcases (show l = 2 ∨ l = 3 ∨ l = 4 by omega) with hh | hh | hh <;> dsimp [b] <;> rw [hh]
    · rfl
    · rfl
    · simpa only [degree,ite_true,pow_zero,mul_one,L] using
        (by decide : 1 ≤ SquareCodegrees.constant)
  have save : a + b ≤ 3 * (k + 2 - T.card) - 1 := by
    have pos : 0 < P.card ∨ T.card ≠ k - 1 := hgood.imp card_pos.mpr id
    dsimp [a,b,l]; split <;> (try split) <;> omega
  calc
    _ ≤ (3 * (L * n ^ a)) * (L * n ^ b) := by rw [ha]; exact Nat.mul_le_mul_left _ hb
    _ = 3 * L ^ 2 * n ^ (a + b) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn save)

private noncomputable def exRows {V C : Type*} [DecidableEq V] [DecidableEq C]
    (B : Finset (Label V C))
    (e : Label V C) (T : Finset (Label V C)) (k : ℕ) :=
  (rows B e k).filter fun z => T ⊆ oldSet z ∧ z.1 ∉ T ∧ T.card = k - 1

private theorem split_rows {V C : Type*} [DecidableEq V] [DecidableEq C] (B : Finset (Label V C))
    (e : Label V C) (T : Finset (Label V C)) {k : ℕ} (hk : k = 2 ∨ k = 3) :
    ((rows B e k).filter (fun z => T ⊆ oldSet z)) ⊆
      (good T k).biUnion (fun P => forward (triples (system B) e) (system B) T P k
        (5 - k + (T.card - P.card))) ∪ exRows B e T k := by
  classical
  rintro ⟨u,R,S⟩ h
  obtain ⟨hrow,ht⟩ := mem_filter.mp h
  obtain ⟨hr,hs,hu,hsub,hk',_⟩ := mem_rows.mp hrow
  let P := T ∩ {u}
  by_cases ex : u ∉ T ∧ T.card = k - 1
  · exact mem_union_right _ (mem_filter.mpr ⟨hrow,ht,ex⟩)
  have hin : u ∉ S \ R := fun h => (mem_sdiff.mp h).2 hu
  have diff : (S \ R).card + 1 = k := (card_insert_of_notMem hin).symm.trans hk'
  have inc : T \ P ⊆ S \ R := by
    intro x hx
    refine (mem_insert.mp (ht (mem_sdiff.mp hx).1)).resolve_left ?_
    rintro rfl
    exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,mem_singleton_self _⟩)
  have num := card_le_card inc
  rw [card_sdiff_of_subset (show P ⊆ T from inter_subset_left)] at num
  have goodP : P ∈ good T k := by
    refine mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left,
      (card_le_card (show P ⊆ {u} from inter_subset_right)).trans_eq (card_singleton u),by omega,?_⟩
    by_cases hm : u ∈ T
    · exact Or.inl ⟨u,mem_inter.mpr ⟨hm,mem_singleton_self _⟩⟩
    · exact Or.inr (fun eq => ex ⟨hm,eq⟩)
  exact mem_union_left _ (mem_biUnion.mpr ⟨P,goodP,mem_forward _ _ hk hr hs
    (triples_uniform _ (fun _ h => AlternatingSquare.uniform B h) e R hr)
    (AlternatingSquare.uniform B hs) hu hsub hk' ht⟩)

private theorem exceptional {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B : Finset (Label V C)) (e : Label V C) (T : Finset (Label V C)) (k : ℕ)
    (hk : Fintype.card C ≤ Fintype.card V) (hn : 0 < Fintype.card V) (h2 : 2 ≤ k) (h3 : k ≤ 3) :
    (exRows B e T k).card ≤ 270 * SquareCodegrees.constant ^ 2 * Fintype.card V ^
      (3 * (k + 2 - T.card) - 1) := by
  classical
  let F := triples (system B) e
  let A := system B
  let n := Fintype.card V
  let L := SquareCodegrees.constant
  let J := exRows B e T k
  by_cases non : J.Nonempty
  · obtain ⟨z₀,h₀⟩ := non
    have hcnt := (mem_filter.mp h₀).2.2.2
    have data {z : Row (Label V C)} (hz : z ∈ J) : z.2.1 ∈ F ∧ z.2.2 ∈ A ∧ z.1 ∈ z.2.1 ∧
        z.2.1.erase z.1 ⊆ z.2.2 ∧ z.2.2 \ z.2.1 = T ∧
          ∀ h ∈ T, Disjoint ((chart V C).support e) ((chart V C).support h) := by
      obtain ⟨hr,ht,hu',_⟩ := mem_filter.mp hz
      obtain ⟨hf,hs,hu,hi,hc,hd⟩ := mem_rows.mp hr
      have eq := card_insert_of_notMem
        (show z.1 ∉ z.2.2 \ z.2.1 from fun h => (mem_sdiff.mp h).2 hu)
      change (insert z.1 (z.2.2 \ z.2.1)).card = k at hc
      have sub : T ⊆ z.2.2 \ z.2.1 :=
        fun x hx => (mem_insert.mp (ht hx)).resolve_left (fun h => hu' (h ▸ hx))
      have hh := eq_of_subset_of_card_le sub (by omega)
      exact ⟨hf,hs,hu,hi,hh.symm,hh ▸ hd⟩
    rcases (show k = 2 ∨ k = 3 by omega) with rfl | rfl
    · obtain ⟨a,ha⟩ := card_eq_one.mp (show T.card = 1 by omega)
      have dis := (data h₀).2.2.2.2.2 a (ha ▸ mem_singleton_self a)
      let G := triples A a
      let pool := (F ∩ G).biUnion fun R => R.image (fun u => (u,R,insert a R))
      have sub : J ⊆ pool := by
        rintro ⟨u,R,S⟩ hz
        obtain ⟨hr,hs,hu,_,eq,_⟩ := data hz
        change S \ R = T at eq
        have hh := card_sdiff_add_card_inter S R
        rw [eq,ha,card_singleton,AlternatingSquare.uniform B hs] at hh
        have nr : R.card = 3 := triples_uniform _ (fun _ h => AlternatingSquare.uniform B h) e R hr
        have hi : S ∩ R = R := eq_of_subset_of_card_le inter_subset_right (by omega)
        have subR : R ⊆ S := hi ▸ inter_subset_left
        have eqS : insert a R = S := by
          rw [← singleton_union,← ha,← eq,sdiff_union_self_eq_union,union_eq_left.mpr subR]
        have haR : a ∉ R := (mem_sdiff.mp ((eq.trans ha) ▸ mem_singleton_self a)).2
        have er : S.erase a = R := eqS ▸ erase_insert haR
        have hG : R ∈ G := mem_image.mpr ⟨S,mem_filter.mpr ⟨hs,eqS ▸ mem_insert_self ..⟩,er⟩
        exact mem_biUnion.mpr ⟨R,mem_inter.mpr ⟨hr,hG⟩,mem_image.mpr ⟨u,hu,by rw [eqS]⟩⟩
      have hh := (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ 3
        (fun R hr => card_image_le.trans_eq
        (triples_uniform _ (fun _ h => AlternatingSquare.uniform B h) e R
          (mem_inter.mp hr).1))).trans
        (Nat.mul_le_mul_right _ (TwinSquareLink.common_triples B hk hn dis)))
      change J.card ≤ _
      rw [show T.card = 1 by omega]
      refine hh.trans ?_
      calc
        _ = (270 * L) * n ^ 8 := by dsimp [L,n]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by decide : 270 * SquareCodegrees.constant ≤
          270 * SquareCodegrees.constant ^ 2)
    · have hT : T.card = 2 := by omega
      let pool := (link A T).biUnion fun S => (S.powersetCard 2).biUnion fun P =>
        (link F P).biUnion fun R => R.image (fun u => (u,R,S))
      have sub : J ⊆ pool := by
        rintro ⟨u,R,S⟩ hz
        obtain ⟨hr,hs,hu,hsub,eq,_⟩ := data hz
        change S \ R = T at eq
        let P := R.erase u
        have hr' := triples_uniform _ (fun _ h => AlternatingSquare.uniform B h) e R hr
        have hP : P.card = 2 := by rw [show P.card = _ from card_erase_of_mem hu,hr']
        exact mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨hs,eq ▸ sdiff_subset⟩,mem_biUnion.mpr
          ⟨P,mem_powersetCard.mpr ⟨hsub,hP⟩,mem_biUnion.mpr ⟨R,mem_filter.mpr ⟨hr,erase_subset ..⟩,
            mem_image.mpr ⟨u,hu,rfl⟩⟩⟩⟩
      have sizeR (P : Finset (Label V C)) (hp : P.card = 2) : (link F P).card ≤ L * n^2 :=
        (SquareCodegrees.rooted_profile B hk hn e P).trans_eq (by rw [hp]; rfl)
      have sizeS : (link A T).card ≤ L * n^5 :=
        (SquareCodegrees.pinned_squares B T hk hn (by omega) (by omega)).trans_eq (by rw [hT]; rfl)
      have hh : J.card ≤ (L * n^5) * (6 * (L * n^2 * 3)) := by
        apply (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ _ ?_).trans
          (Nat.mul_le_mul_right _ sizeS))
        intro S hs
        have six : (S.powersetCard 2).card = 6 := by
          rw [card_powersetCard,AlternatingSquare.uniform B (mem_filter.mp hs).1]; decide
        refine (card_biUnion_le_card_mul _ _ _ ?_).trans_eq (congrArg (· * _) six)
        intro P hp
        apply (card_biUnion_le_card_mul _ _ 3 ?_).trans
          (Nat.mul_le_mul_right _ (sizeR P (mem_powersetCard.mp hp).2))
        intro R hr
        exact card_image_le.trans_eq (triples_uniform _ (fun _ h => AlternatingSquare.uniform B h)
          e R (mem_filter.mp hr).1)
      rw [hT]
      exact hh.trans ((show (L*n^5)*(6*(L*n^2*3)) = (18*L^2)*n^7 by ring).le.trans (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (by decide : 18 ≤ 270))
        (Nat.pow_le_pow_right hn (by decide : 7 ≤ 8))))
  · change J.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp non,card_empty]; exact Nat.zero_le _

/- Every pin count saves a factor of $n$ on the $d^2$ scale of the number of grade-one
promotion attempts having a two-old internal blocker. -/
private theorem pinned {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B : Finset (Label V C)) (e : Label V C) (T : Finset (Label V C)) (k : ℕ)
    (hk : Fintype.card C ≤ Fintype.card V) (hn : 0 < Fintype.card V) (h2 : 2 ≤ k) (h3 : k ≤ 3)
    (ht : T.card ≤ k) : ((rows B e k).filter (fun z => T ⊆ oldSet z)).card ≤
      294 * SquareCodegrees.constant ^ 2 * Fintype.card V ^ (3 * (k + 2 - T.card) - 1) := by
  have hs := card_le_card (split_rows B e T (show k = 2 ∨ k = 3 by omega))
  exact hs.trans ((card_union_le ..).trans ((Nat.add_le_add (regular B e T k hk hn h2 h3 ht)
    (exceptional B e T k hk hn h2 h3)).trans_eq (by ring)))

/-- **A sibling-history diagram with a marked label.** Pair a further label $g$ with a sibling row
$(b,P,S)$. Membership in the marked family will require $g\in P\setminus\{b\}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
abbrev Picked (E : Type*) := E × Row E

/-- **Required labels of a marked diagram.** For $(g,b,P,S)$ insert $g$ into $S\setminus P$ when
$j=0$; otherwise insert $g$ into $\{b\}\cup(S\setminus P)$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def required {E : Type*} [DecidableEq E] (j : ℕ) (w : Picked E) :=
  insert w.1 (if j = 0 then w.2.2.2 \ w.2.2.1 else oldSet w.2)

/-- **Adding the selected mark to a sibling diagram.** To each admissible row $(b,P,S)$ for the
fixed root and parameter $k$, attach each possible $g\in P\setminus\{b\}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable def marked {V C : Type*} [DecidableEq V] [DecidableEq C] (B : Finset (Label V C))
    (e : Label V C) (k : ℕ) : Finset (Picked (Label V C)) :=
  (rows B e k).biUnion fun z => (z.2.1.erase z.1).image fun g => (g,z)

/-- **Membership of a marked sibling diagram.** A marked diagram belongs to the size-$k$ family
precisely when its underlying sibling row belongs there and its mark is in the rooted triple
outside the distinguished label.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem mem_marked {V C : Type*} [DecidableEq V] [DecidableEq C] {B : Finset (Label V C)}
    {e : Label V C} {k : ℕ} {w : Picked (Label V C)} : w ∈ marked B e k ↔
    w.2 ∈ rows B e k ∧ w.1 ∈ w.2.2.1.erase w.2.1 := by
  rcases w with ⟨g,z⟩; simp [marked]

/-- **Number of required labels in a marked row.** For an admissible marked diagram with old-set
size $k$, the required set at grade $j\leq1$ has size exactly $k+j$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem card_required {V C : Type*} [DecidableEq V] [DecidableEq C] {B : Finset (Label V C)}
    {e : Label V C} {k j : ℕ} (hj : j ≤ 1) {w : Picked (Label V C)} (hw : w ∈ marked B e k) :
    (required j w).card = k + j := by
  obtain ⟨hr,hg⟩ := mem_marked.mp hw
  obtain ⟨_,_,hu,_,hc,_⟩ := mem_rows.mp hr
  let d := w.2.2.2 \ w.2.2.1
  have h₁ : w.2.1 ∉ d := fun h => (mem_sdiff.mp h).2 hu
  have h₂ : w.1 ∉ d := fun h => (mem_sdiff.mp h).2 (mem_erase.mp hg).2
  have h₃ : w.1 ∉ oldSet w.2 := fun h => (mem_insert.mp h).elim (mem_erase.mp hg).1 h₂
  have eq : d.card + 1 = k := (card_insert_of_notMem h₁).symm.trans hc
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · simp only [required,ite_true,Nat.add_zero]; exact (card_insert_of_notMem h₂).trans eq
  · simp only [required,one_ne_zero,ite_false,card_insert_of_notMem h₃,hc]

private theorem marked_forward {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B : Finset (Label V C)) (e g : Label V C) (T P : Finset (Label V C)) (k l : ℕ)
    (hg : g ∉ P) (hk : Fintype.card C ≤ Fintype.card V) (hn : 0 < Fintype.card V)
    (hl₀ : 1 ≤ l) (hl₁ : l ≤ 4) :
    (forward (link (triples (system B) e) {g}) (system B) T P k l).card ≤
      3 * SquareCodegrees.linkProfile (Fintype.card V) (P.card + 1) *
        degree (Fintype.card V) l := by
  let F := triples (system B) e
  let G := link F {g}
  have incl : link G P ⊆ link F (insert g P) := by
    intro S h
    obtain ⟨hG,hP⟩ := mem_filter.mp h
    obtain ⟨hF,gg⟩ := mem_filter.mp hG
    exact mem_filter.mpr ⟨hF,insert_subset (singleton_subset_iff.mp gg) hP⟩
  have hl := (card_le_card incl).trans (SquareCodegrees.rooted_profile B hk hn e (insert g P))
  rw [card_insert_of_notMem hg] at hl
  have bound := (first_card G P (fun R hr => triples_uniform _
    (fun _ h => AlternatingSquare.uniform B h) e R (mem_filter.mp hr).1)).trans
      (Nat.mul_le_mul_right 3 hl)
  refine (card_biUnion_le_card_mul _ _ (degree (Fintype.card V) l) ?_).trans
    ((Nat.mul_le_mul_right _ bound).trans_eq (by ring))
  rintro ⟨u,R⟩ _
  dsimp only
  split
  · rename_i heq
    exact card_image_le.trans ((initial B hk hn _ (by omega) (by omega)).trans_eq (congrArg _ heq))
  · simp

private def masksWith {E : Type*} [DecidableEq E] (g : E) (T : Finset E) (k : ℕ) :=
  T.powerset.filter fun P => P.card ≤ 1 ∧ g ∉ P ∧ T.card - P.card ≤ k - 1

/-- **Counting pinned marked sibling diagrams.** On $n>0$ vertices with at most $n$ colours, for
$k=2,3$, $j=0,1$ and $|T|\leq k+j$, the number of marked diagrams at a fixed root whose required
set contains $T$ is at most $978L_0^2 n^{3(k+2-|T|)-1}$, with $L_0=16\cdot9^{10}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem marked_pins {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B : Finset (Label V C)) (e : Label V C) (T : Finset (Label V C)) (k j : ℕ)
    (hk : Fintype.card C ≤ Fintype.card V) (hn : 0 < Fintype.card V) (h2 : 2 ≤ k) (h3 : k ≤ 3)
    (hj : j ≤ 1) (ht : T.card ≤ k + j) :
    ((marked B e k).filter (fun w => T ⊆ required j w)).card ≤
      978 * SquareCodegrees.constant ^ 2 * Fintype.card V ^ (3 * (k + 2 - T.card) - 1) := by
  classical
  let n := Fintype.card V
  let L := SquareCodegrees.constant
  let F := triples (system B) e
  let D := rows B e k
  let J := (marked B e k).filter fun w => T ⊆ required j w
  let Z := L^2 * n ^ (3 * (k + 2 - T.card) - 1)
  let miss := (D.filter fun z => T ⊆ oldSet z).biUnion fun z => z.2.1.image fun g => (g,z)
  let cover (g : Label V C) := (masksWith g (T.erase g) k).biUnion fun P =>
    forward (link F {g}) (system B) (T.erase g) P k (5 - k + ((T.erase g).card - P.card))
  let fixed := T.biUnion fun g => (cover g).image (g,·)
  have inc {w : Picked (Label V C)} (h : w ∈ J) : T ⊆ insert w.1 (oldSet w.2) := by
    apply (mem_filter.mp h).2.trans (insert_subset_insert _ ?_)
    split
    · exact subset_insert ..
    · exact Subset.rfl
  have sub : J ⊆ miss ∪ fixed := by
    rintro ⟨g,z⟩ hw
    obtain ⟨hz,hg⟩ := mem_marked.mp (mem_filter.mp hw).1
    obtain ⟨hr,hs,hu,hsub,hc,_⟩ := mem_rows.mp hz
    by_cases ht' : g ∈ T
    · let T' := T.erase g
      let P := T' ∩ {z.1}
      have old : T' ⊆ oldSet z := fun _ hx =>
        (mem_insert.mp (inc hw (mem_erase.mp hx).2)).resolve_left
        (mem_erase.mp hx).1
      have tsub : T' \ P ⊆ z.2.2 \ z.2.1 := by
        intro x hx
        apply (mem_insert.mp (old (mem_sdiff.mp hx).1)).resolve_left
        intro heq
        exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,mem_singleton.mpr heq⟩)
      have sc : (z.2.2 \ z.2.1).card + 1 = k :=
        (card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 hu)).symm.trans hc
      have num := card_le_card tsub
      rw [card_sdiff_of_subset (show P ⊆ T' from inter_subset_left)] at num
      have hP : P ∈ masksWith g T' k := mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left,
        (card_le_card (show P ⊆ {z.1} from inter_subset_right)).trans_eq (card_singleton _),
        (fun h => (notMem_erase g T) (mem_inter.mp h).1),by omega⟩
      refine mem_union_right _ (mem_biUnion.mpr ⟨g,ht',mem_image.mpr ⟨z,?_,rfl⟩⟩)
      exact mem_biUnion.mpr ⟨P,hP,mem_forward _ _ (by omega) (mem_filter.mpr ⟨hr,
        singleton_subset_iff.mpr (mem_erase.mp hg).2⟩) hs (triples_uniform _
          (fun _ h => AlternatingSquare.uniform B h) e _ hr) (AlternatingSquare.uniform B hs)
        hu hsub hc old⟩
    · have TT : T ⊆ oldSet z := fun x hx => (mem_insert.mp (inc hw hx)).resolve_left (fun eq =>
        ht' ((show x = g from eq) ▸ hx))
      exact mem_union_left _ (mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨hz,TT⟩,
        mem_image.mpr ⟨g,(mem_erase.mp hg).2,rfl⟩⟩)
  have miss_cap : miss.card ≤ 882 * Z := by
    let H := D.filter fun z => T ⊆ oldSet z
    by_cases htk : T.card ≤ k
    · have hs := pinned B e T k hk hn h2 h3 htk
      refine (card_biUnion_le_card_mul _ _ 3 ?_).trans ((Nat.mul_le_mul_right 3 hs).trans_eq ?_)
      · intro z hz
        have hr := (mem_rows.mp (mem_filter.mp hz).1).1
        exact card_image_le.trans_eq (triples_uniform _
          (fun _ h => AlternatingSquare.uniform B h) e _ hr)
      · dsimp [Z,L,n]; ring
    · have he : H = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => htk
          ((card_le_card (mem_filter.mp hz).2).trans_eq (mem_rows.mp
            (mem_filter.mp hz).1).2.2.2.2.1)
      change (H.biUnion _).card ≤ _
      simp [he]
  have cg (g : Label V C) (hg : g ∈ T) : (cover g).card ≤ 24 * Z := by
    let T' := T.erase g
    have he : T'.card + 1 = T.card := by rw [show T'.card = _ from card_erase_of_mem hg];
                                         have hpos := card_pos.mpr (show T.Nonempty from ⟨g,hg⟩)
                                         omega
    have num : (masksWith g T' k).card ≤ 8 := by
      refine (card_filter_le ..).trans ?_
      rw [card_powerset]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (show T'.card ≤ 3 by omega)
    refine (card_biUnion_le_card_mul _ _ (3*Z) ?_).trans ((Nat.mul_le_mul_right _ num).trans_eq
      (by ring))
    intro P hp
    change P ∈ masksWith g T' k at hp
    obtain ⟨hpT,hpc,hgP,hrest⟩ := mem_filter.mp hp
    have ple := card_le_card (mem_powerset.mp hpT)
    let l := 5 - k + (T'.card - P.card)
    have hl : 2 ≤ l ∧ l ≤ 4 := by dsimp [l]; omega
    let a := 5 - 3 * P.card
    let b := if l = 4 then 0 else if l = 3 then 2 else 5
    have firstEq : SquareCodegrees.linkProfile n (P.card + 1) = L * n ^ a := by
      rcases (show P.card = 0 ∨ P.card = 1 by omega) with hh | hh <;> dsimp [a] <;> rw [hh] <;> rfl
    have secondLe : degree n l ≤ L * n ^ b := by
      rcases (show l = 2 ∨ l = 3 ∨ l = 4 by omega) with hh | hh | hh <;> dsimp [b] <;> rw [hh]
      · rfl
      · rfl
      · simpa only [degree,ite_true,pow_zero,mul_one,L] using
        (by decide : 1 ≤ SquareCodegrees.constant)
    have save : a+b ≤ 3*(k + 2 - T.card)-1 := by
      dsimp [a,b,l]; split <;> (try split) <;> omega
    have h := marked_forward B e g T' P k l hgP hk hn (by omega) hl.2
    rw [firstEq] at h
    refine h.trans ((Nat.mul_le_mul_left _ secondLe).trans ?_)
    calc
      _ = 3 * (L ^ 2 * n ^ (a+b)) := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn save))
  have fix_cap : fixed.card ≤ 4 * (24*Z) := (card_biUnion_le_card_mul _ _ _ (fun g hg =>
    card_image_le.trans (cg g hg))).trans (Nat.mul_le_mul_right _ (by omega))
  exact (card_le_card sub).trans ((card_union_le ..).trans
    ((Nat.add_le_add miss_cap fix_cap).trans_eq
    (by dsimp [Z,L,n]; ring)))

end SiblingHistory

attribute [inherit_doc SiblingHistory.rows] SiblingHistory.rows.eq_1
attribute [inherit_doc SiblingHistory.required] SiblingHistory.required.eq_1
attribute [inherit_doc SiblingHistory.marked] SiblingHistory.marked.eq_1

end FourFiveColouring
