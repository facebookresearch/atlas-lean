/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Chain

import Mathlib.Tactic

/-!
# Rotations of paths with a restricted set of pivots

Paths are lists without repetition. A rotation of `l ++ z :: p :: l'` with head `a` uses a pair
`a, p` of the relation `Q` with pivot `p ∈ W` and gives `z :: (l.reverse ++ p :: l')`.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

variable {V : Type*}

/-- One rotation with a pivot in `W`. -/
def RotStep (Q : V → V → Prop) (W : Set V) (P P' : List V) : Prop :=
  ∃ l z p l' a, P = l ++ z :: p :: l' ∧ (l ++ [z]).head? = some a ∧ p ∈ W ∧ Q a p ∧
    P' = z :: (l.reverse ++ p :: l')

/-- Lists reachable from `P` by exactly `j` rotations using `Q` and pivots in `W`. -/
inductive RotReach (Q : V → V → Prop) (W : Set V) (P : List V) : ℕ → List V → Prop
  | zero : RotReach Q W P 0 P
  | succ {j : ℕ} {P' P'' : List V} : RotReach Q W P j P' → RotStep Q W P' P'' →
      RotReach Q W P (j + 1) P''

/-- The heads of the paths reached by at most `j` rotations. -/
def rotHeads (Q : V → V → Prop) (W : Set V) (P : List V) (j : ℕ) : Set V :=
  {a | ∃ i ≤ j, ∃ P', RotReach Q W P i P' ∧ P'.head? = some a}

/-- Allowing more rotations can only enlarge the set of attainable heads. -/
theorem rotHeads_mono {Q : V → V → Prop} {W : Set V} {P : List V} {i j : ℕ} (h : i ≤ j) :
    rotHeads Q W P i ⊆ rotHeads Q W P j :=
  fun _ ⟨k, hk, h2⟩ => ⟨k, hk.trans h, h2⟩

/-- A rotation remains valid when the set of permitted pivots is enlarged. -/
theorem RotStep.mono {Q : V → V → Prop} {W W' : Set V} (hW : W ⊆ W') {P P' : List V}
    (h : RotStep Q W P P') : RotStep Q W' P P' := by
  obtain ⟨l, z, p, l', a, h1, h2, h3, h4, h5⟩ := h
  exact ⟨l, z, p, l', a, h1, h2, hW h3, h4, h5⟩

private theorem RotStep.perm {Q : V → V → Prop} {W : Set V} {P P' : List V} (h : RotStep Q W P P') :
    P'.Perm P := by
  obtain ⟨l, z, p, l', a, rfl, -, -, -, rfl⟩ := h
  refine List.Perm.trans ?_ List.perm_middle.symm
  exact List.Perm.cons _ (List.Perm.append_right _ l.reverse_perm)

/-- A list reached by rotations is a permutation of the original list. -/
theorem RotReach.perm {Q : V → V → Prop} {W : Set V} {P P' : List V} {j : ℕ}
    (h : RotReach Q W P j P') : P'.Perm P := by
  induction h with
  | zero => exact List.Perm.refl _
  | succ _ h2 ih => exact h2.perm.trans ih

/-- A single rotation preserves the last vertex of the list. -/
theorem RotStep.getLast? {Q : V → V → Prop} {W : Set V} {P P' : List V} (h : RotStep Q W P P') :
    P'.getLast? = P.getLast? := by
  obtain ⟨l, z, p, l', a, rfl, -, -, -, rfl⟩ := h
  have h1 : z :: (l.reverse ++ p :: l') = (z :: l.reverse) ++ p :: l' := rfl
  have h2 : l ++ z :: p :: l' = (l ++ [z]) ++ p :: l' := by simp
  obtain ⟨c, hc⟩ : ∃ c, (p :: l').getLast? = some c :=
    ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil p l')⟩
  rw [h1, h2, List.getLast?_append, List.getLast?_append, hc]
  rfl

/-- A sequence of rotations preserves the last vertex of the list. -/
theorem RotReach.getLast? {Q : V → V → Prop} {W : Set V} {P P' : List V} {j : ℕ}
    (h : RotReach Q W P j P') : P'.getLast? = P.getLast? := by
  induction h with
  | zero => rfl
  | succ _ h2 ih => rw [h2.getLast?, ih]

/-- One rotation preserves a chain for a symmetric relation that contains the rotation pairs. -/
theorem RotStep.isChain {Q : V → V → Prop} {W : Set V} {E : V → V → Prop}
    (hE : ∀ x y, E x y → E y x) {P P' : List V} (h : RotStep Q W P P') (hP : P.IsChain E)
    (hQ : ∀ a p, P.head? = some a → p ∈ W → Q a p → E a p) : P'.IsChain E := by
  obtain ⟨l, z, p, l', a, rfl, ha, hp, hap, rfl⟩ := h
  have h1 : l ++ z :: p :: l' = (l ++ [z]) ++ p :: l' := by simp
  have h2 : z :: (l.reverse ++ p :: l') = (l ++ [z]).reverse ++ p :: l' := by simp
  have h3 : (l ++ z :: p :: l').head? = some a := by
    rw [h1, List.head?_append, ha]; rfl
  have h4 := hQ a p h3 hp hap
  rw [h1, List.isChain_append] at hP
  rw [h2, List.isChain_append]
  refine ⟨?_, hP.2.1, ?_⟩
  · rw [List.isChain_reverse]
    exact hP.1.imp fun x y hxy => hE x y hxy
  · intro x hx y hy
    rw [List.getLast?_reverse, ha] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
    subst hx hy
    exact h4

/-- The vertices `x` and `y` are consecutive in the list `P` in either order. -/
def Consec (P : List V) (x y : V) : Prop := [x, y] <:+: P ∨ [y, x] <:+: P

/-- The unordered consecutive-pair relation is symmetric. -/
theorem Consec.symm {P : List V} {x y : V} (h : Consec P x y) : Consec P y x := Or.symm h

/-- An adjacent pair avoiding a separating vertex occurs entirely before it or entirely after it.
-/
theorem infix_pair_of_append {A B : List V} {x y z : V} (h : [x, y] <:+: A ++ z :: B)
    (hx : x ≠ z) (hy : y ≠ z) : [x, y] <:+: A ∨ [x, y] <:+: B := by
  obtain ⟨s, t, h⟩ := h
  have h' : s ++ (x :: y :: t) = A ++ z :: B := by simpa using h
  rcases List.append_eq_append_iff.mp h' with ⟨u, h1, h2⟩ | ⟨u, h1, h2⟩
  · -- `A = s ++ u`, `x :: y :: t = u ++ z :: B`
    match u, h2 with
    | [], h2 =>
      simp only [List.nil_append, List.cons.injEq] at h2
      exact absurd h2.1 hx
    | [c], h2 =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
      exact absurd h2.2.1 hy
    | c :: c' :: u', h2 =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl, -⟩ := h2
      exact .inl ⟨s, u', by rw [h1]; simp⟩
  · -- `s = A ++ u`, `z :: B = u ++ x :: y :: t`
    match u, h2 with
    | [], h2 =>
      simp only [List.nil_append, List.cons.injEq] at h2
      exact absurd h2.1.symm hx
    | c :: u', h2 =>
      simp only [List.cons_append, List.cons.injEq] at h2
      exact .inr ⟨u', t, by rw [h2.2]; simp⟩

private theorem RotStep.consec {Q : V → V → Prop} {W : Set V} {P P' : List V} (h : RotStep Q W P P')
    {x y : V} (hxy : Consec P x y) (hx : P'.head? ≠ some x) (hy : P'.head? ≠ some y) :
    Consec P' x y := by
  obtain ⟨l, z, p, l', a, rfl, -, -, -, rfl⟩ := h
  simp only [List.head?_cons, ne_eq, Option.some.injEq] at hx hy
  have key : ∀ x y : V, x ≠ z → y ≠ z → [x, y] <:+: l ++ z :: p :: l' →
      Consec (z :: (l.reverse ++ p :: l')) x y := by
    intro x y hx hy h
    rcases infix_pair_of_append h hx hy with h | h
    · refine .inr ?_
      have h1 : [y, x] <:+: l.reverse := by
        have := List.reverse_infix.mpr h
        simpa using this
      exact h1.trans ⟨[z], p :: l', by simp⟩
    · exact .inl (h.trans ⟨z :: l.reverse, [], by simp⟩)
  rcases hxy with h | h
  · exact key x y (Ne.symm hx) (Ne.symm hy) h
  · exact (key y x (Ne.symm hy) (Ne.symm hx) h).symm

private theorem RotReach.consec {Q : V → V → Prop} {W : Set V} {P P' : List V} {j : ℕ}
    (h : RotReach Q W P j P') {x y : V} (hxy : Consec P x y) (hx : x ∉ rotHeads Q W P j)
    (hy : y ∉ rotHeads Q W P j) : Consec P' x y := by
  induction h with
  | zero => exact hxy
  | @succ j P' P'' h1 h2 ih =>
    refine h2.consec (ih (fun h => hx (rotHeads_mono (by omega) h))
      fun h => hy (rotHeads_mono (by omega) h)) ?_ ?_
    · exact fun h => hx ⟨j + 1, le_rfl, _, h1.succ h2, h⟩
    · exact fun h => hy ⟨j + 1, le_rfl, _, h1.succ h2, h⟩

/-- In a duplicate-free list, two occurrences of a vertex with predecessors have the same
predecessor. -/
theorem nodup_pred_unique {A B A' B' : List V} {x y p : V} (hn : (A ++ x :: p :: B).Nodup)
    (h : A ++ x :: p :: B = A' ++ y :: p :: B') : x = y := by
  have h1 : (A ++ [x]) ++ p :: B = (A' ++ [y]) ++ p :: B' := by simpa using h
  have hn1 : ((A ++ [x]) ++ p :: B).Nodup := by simpa using hn
  have hn2 : ((A' ++ [y]) ++ p :: B').Nodup := by rw [← h1]; exact hn1
  have h2 : A ++ [x] = A' ++ [y] := by
    rcases List.append_eq_append_iff.mp h1 with ⟨u, h3, h4⟩ | ⟨u, h3, h4⟩
    · match u, h4 with
      | [], _ => simpa using h3.symm
      | c :: u', h4 =>
        simp only [List.cons_append, List.cons.injEq] at h4
        obtain ⟨rfl, -⟩ := h4
        rw [h3] at hn2
        simp [List.nodup_append] at hn2
    · match u, h4 with
      | [], _ => simpa using h3
      | c :: u', h4 =>
        simp only [List.cons_append, List.cons.injEq] at h4
        obtain ⟨rfl, -⟩ := h4
        rw [h3] at hn1
        simp [List.nodup_append] at hn1
  have h3 := congrArg List.getLast? h2
  simpa using h3

/-- For an interior pivot adjacent to an attainable head under the stated path hypotheses, either
the pivot is already attainable or one of its two original neighbours is attainable within one more
rotation. -/
theorem posa_step {Q : V → V → Prop} {W : Set V} {P P' : List V} {j : ℕ} (hP : P.Nodup)
    (h : RotReach Q W P j P') {a u p w : V} (ha : P'.head? = some a) (hp : p ∈ W) (hap : Q a p)
    (hup : Consec P u p) (hpw : Consec P p w) (huw : u ≠ w) :
    p ∈ rotHeads Q W P j ∨ u ∈ rotHeads Q W P (j + 1) ∨ w ∈ rotHeads Q W P (j + 1) := by
  by_contra hno
  push Not at hno
  obtain ⟨n1, n2, n3⟩ := hno
  have m2 : u ∉ rotHeads Q W P j := fun h => n2 (rotHeads_mono (by omega) h)
  have m3 : w ∉ rotHeads Q W P j := fun h => n3 (rotHeads_mono (by omega) h)
  have c1 := h.consec hup m2 n1
  have c2 := h.consec hpw n1 m3
  have hn : P'.Nodup := h.perm.nodup_iff.mpr hP
  have hpP : p ∈ P' := by
    rcases c1 with h1 | h1 <;> exact h1.subset (by simp)
  -- the predecessor of `p`
  obtain ⟨s, t, hst⟩ := List.append_of_mem hpP
  rcases List.eq_nil_or_concat s with rfl | ⟨l, z, rfl⟩
  · refine n1 ⟨j, le_rfl, P', h, ?_⟩
    rw [hst]; rfl
  have hst' : P' = l ++ z :: p :: t := by rw [hst]; simp
  have hz : z ∈ rotHeads Q W P (j + 1) := by
    refine ⟨j + 1, le_rfl, z :: (l.reverse ++ p :: t), h.succ ?_, rfl⟩
    refine ⟨l, z, p, t, a, hst', ?_, hp, hap, rfl⟩
    rw [hst'] at ha
    cases l with
    | nil => simpa using ha
    | cons c l => simpa using ha
  have hpred : ∀ y, [y, p] <:+: P' → y = z := by
    rintro y ⟨A, B, hAB⟩
    have h1 : A ++ y :: p :: B = l ++ z :: p :: t := by rw [← hst', ← hAB]; simp
    exact nodup_pred_unique (by rw [h1, ← hst']; exact hn) h1
  have hsucc : ∀ y y', [p, y] <:+: P' → [p, y'] <:+: P' → y = y' := by
    rintro y y' ⟨A, B, hAB⟩ ⟨A', B', hAB'⟩
    have hr : P'.reverse.Nodup := List.nodup_reverse.mpr hn
    have h1 : B.reverse ++ y :: p :: A.reverse = P'.reverse := by rw [← hAB]; simp
    have h2 : B'.reverse ++ y' :: p :: A'.reverse = P'.reverse := by rw [← hAB']; simp
    exact nodup_pred_unique (by rw [h1]; exact hr) (h1.trans h2.symm)
  rcases c1 with h1 | h1
  · exact n2 (hpred u h1 ▸ hz)
  · rcases c2 with h2 | h2
    · exact huw (hsucc u w h1 h2)
    · exact n3 (hpred w h2 ▸ hz)

/- A rotation breaks at most one piece of a path cut into pieces. -/
private theorem RotStep.pieces {Q : V → V → Prop} {W : Set V} {P P' : List V} (h : RotStep Q W P P')
    {L : List (List V)} (hL : L.flatten = P) : ∃ L' : List (List V), L'.flatten = P' ∧
      ∃ B₀, ∀ B, (B ∈ L ∨ B.reverse ∈ L) → B ≠ B₀ → B ≠ B₀.reverse → B ∈ L' ∨ B.reverse ∈ L' := by
  obtain ⟨l, z, p, l', a, rfl, -, -, -, rfl⟩ := h
  -- find the piece with `p`
  have key : ∀ (L : List (List V)) (A : List V), L.flatten = A ++ p :: l' →
      ∃ L₁ B₁ B₂ L₂, L = L₁ ++ (B₁ ++ p :: B₂) :: L₂ ∧ A = L₁.flatten ++ B₁ ∧
        l' = B₂ ++ L₂.flatten := by
    intro L
    induction L with
    | nil => intro A hA; simp at hA
    | cons B L ih =>
      intro A hA
      rw [List.flatten_cons] at hA
      rcases List.append_eq_append_iff.mp hA with ⟨u, h1, h2⟩ | ⟨u, h1, h2⟩
      · obtain ⟨L₁, B₁, B₂, L₂, rfl, h4, h5⟩ := ih u h2
        exact ⟨B :: L₁, B₁, B₂, L₂, rfl, by rw [h1, h4]; simp, h5⟩
      · match u, h2 with
        | [], h2 =>
          obtain ⟨L₁, B₁, B₂, L₂, rfl, h4, h5⟩ := ih [] (by simpa using h2.symm)
          refine ⟨B :: L₁, B₁, B₂, L₂, rfl, ?_, h5⟩
          rw [List.append_nil] at h1
          rw [List.flatten_cons, List.append_assoc, ← h4, List.append_nil, h1]
        | c :: u, h2 =>
          simp only [List.cons_append, List.cons.injEq] at h2
          obtain ⟨rfl, h2⟩ := h2
          exact ⟨[], A, u, L, by rw [h1]; rfl, by simp, h2⟩
  obtain ⟨L₁, B₁, B₂, L₂, rfl, h1, h2⟩ := key L (l ++ [z]) (by rw [hL]; simp)
  refine ⟨B₁.reverse :: ((L₁.map List.reverse).reverse ++ (p :: B₂) :: L₂), ?_, B₁ ++ p :: B₂, ?_⟩
  · have h3 : (L₁.map List.reverse).reverse.flatten = L₁.flatten.reverse := by
      rw [List.reverse_flatten]
    rw [List.flatten_cons, List.flatten_append, h3, List.flatten_cons]
    have h4 : z :: l.reverse = (l ++ [z]).reverse := by simp
    have h5 : z :: (l.reverse ++ p :: l') = (l ++ [z]).reverse ++ p :: l' := by simp
    rw [h5, h1, h2, List.reverse_append]
    simp
  · intro B hB hne hne'
    have h6 : ∀ C, C ∈ L₁ ++ (B₁ ++ p :: B₂) :: L₂ → C ≠ B₁ ++ p :: B₂ →
        C ∈ B₁.reverse :: ((L₁.map List.reverse).reverse ++ (p :: B₂) :: L₂) ∨
        C.reverse ∈ B₁.reverse :: ((L₁.map List.reverse).reverse ++ (p :: B₂) :: L₂) := by
      intro C hC hCne
      rw [List.mem_append, List.mem_cons] at hC
      rcases hC with h | h | h
      · refine .inr (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
        rw [List.mem_reverse, List.mem_map]
        exact ⟨C, h, rfl⟩
      · exact absurd h hCne
      · exact .inl (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
    rcases hB with h | h
    · exact h6 B h hne
    · have h7 := h6 B.reverse h fun h8 => hne' (by rw [← h8, List.reverse_reverse])
      rw [List.reverse_reverse] at h7
      exact h7.symm

/-- A path reached within `j` rotations admits a partition retaining all but at most `j` original
blocks up to reversal. -/
theorem RotReach.pieces {Q : V → V → Prop} {W : Set V} {P P' : List V} {j : ℕ}
    (h : RotReach Q W P j P') {L : List (List V)} (hL : L.flatten = P) :
    ∃ L' : List (List V), L'.flatten = P' ∧ ∃ X : List (List V), X.length = j ∧
      ∀ B, (B ∈ L ∨ B.reverse ∈ L) → B ∉ X → B.reverse ∉ X → B ∈ L' ∨ B.reverse ∈ L' := by
  induction h with
  | zero => exact ⟨L, hL, [], rfl, fun B hB _ _ => hB⟩
  | succ _ h2 ih =>
    obtain ⟨L', h3, X, h4, h5⟩ := ih
    obtain ⟨L'', h6, B₀, h7⟩ := h2.pieces h3
    refine ⟨L'', h6, B₀ :: X, by simp [h4], fun B hB n1 n2 => ?_⟩
    rw [List.mem_cons, not_or] at n1 n2
    refine h7 B (h5 B hB n1.2 n2.2) n1.1 fun h8 => n2.1 ?_
    rw [h8, List.reverse_reverse]

/-- A rotation remains valid after the same suffix is appended to both paths. -/
theorem RotStep.append {Q : V → V → Prop} {W : Set V} {P P' : List V} (h : RotStep Q W P P')
    (R : List V) : RotStep Q W (P ++ R) (P' ++ R) := by
  obtain ⟨l, z, p, l', a, rfl, h1, h2, h3, rfl⟩ := h
  exact ⟨l, z, p, l' ++ R, a, by simp, h1, h2, h3, by simp⟩

/-- Paths obtained by rotations whose heads lie in `A`, and by reversals. -/
inductive RotRev (Q : V → V → Prop) (W A : Set V) (P : List V) : List V → Prop
  | refl : RotRev Q W A P P
  | step {P' P'' : List V} : RotRev Q W A P P' → (∀ a, P'.head? = some a → a ∈ A) →
      RotStep Q W P' P'' → RotRev Q W A P P''
  | rev {P' : List V} : RotRev Q W A P P' → RotRev Q W A P P'.reverse

/-- Sequences of permitted rotations and reversals can be concatenated. -/
theorem RotRev.trans {Q : V → V → Prop} {W A : Set V} {P P' P'' : List V}
    (h : RotRev Q W A P P') (h' : RotRev Q W A P' P'') : RotRev Q W A P P'' := by
  induction h' with
  | refl => exact h
  | step _ h2 h3 ih => exact ih.step h2 h3
  | rev _ ih => exact ih.rev

/-- Rotations and reversals preserve the list up to permutation. -/
theorem RotRev.perm {Q : V → V → Prop} {W A : Set V} {P P' : List V} (h : RotRev Q W A P P') :
    P'.Perm P := by
  induction h with
  | refl => exact List.Perm.refl _
  | step _ _ h3 ih => exact h3.perm.trans ih
  | rev _ ih => exact (List.reverse_perm _).trans ih

/-- A property preserved by the allowed rotations and reversals holds on every path reachable from
one satisfying it. -/
theorem RotRev.invariant {Q : V → V → Prop} {W A : Set V} {P P' : List V}
    (h : RotRev Q W A P P') {I : List V → Prop} (h0 : I P)
    (h1 : ∀ P₁ P₂, I P₁ → (∀ a, P₁.head? = some a → a ∈ A) → RotStep Q W P₁ P₂ → I P₂)
    (h2 : ∀ P₁, I P₁ → I P₁.reverse) : I P' := by
  induction h with
  | refl => exact h0
  | step _ h3 h4 ih => exact h1 _ _ ih h3 h4
  | rev _ ih => exact h2 _ ih

end MathlibExt.GraphTheory.HamiltonCyclePacking
