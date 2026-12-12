/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-!
# Common reports after disjoint adjacent-pair errors

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, relative Hamming distance, pp. 132–133; §5.5, random errors, p. 160. Vadhan
measures the fraction of coordinates where words disagree. The adjacent-pair flip model and its
common-report radius are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.DisjointDominoErrorRadius
open Bool

/-- **Vertex flip pattern induced by a binary list of edge flips.** Begin with no
edge to the left, and append an unflipped edge on the right. An internal site changes
precisely when its two incident edge bits differ. The first argument stores the left bit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, relative Hamming distance, pp. 132–133; §5.5, random errors, p. 160. Vadhan
measures the fraction of coordinates where words disagree. The adjacent-pair channel and its
vertex disagreement map are defined here. -/
def boundary (p : Bool) : List Bool → List Bool
  | [] => [p]
  | x::s => (p ^^ x)::boundary x s

private def spaced (p : Bool) : List Bool → Prop
  | [] => True
  | x::s => ¬(p=true ∧ x=true) ∧ spaced x s

private def half (turn : Bool) : List Bool → List Bool
  | [] => []
  | false::s => false::half turn s
  | true::s => turn::half (!turn) s

private theorem inject (s : List Bool) : ∀ p l,boundary p s=boundary p l → s=l := by
  induction s with
  | nil => intro p l eq; cases l with
           | nil => rfl
           | cons x xs => cases xs <;> simp [boundary] at eq
  | cons x s ih =>
    intro p l eq; cases l with
    | nil => cases s <;> simp [boundary] at eq
    | cons y l =>
      simp only [boundary,List.cons.injEq] at eq; obtain ⟨e,d⟩ := eq
      have xy : x=y := by cases p <;> cases x <;> cases y <;> simp_all
      subst y; rw [ih _ _ d]
private theorem linear (A : List Bool) : ∀ (B : List Bool) p q,A.length=B.length →
    List.zipWith (· ^^ ·) (boundary p A) (boundary q B)=
      boundary (p ^^ q) (List.zipWith (· ^^ ·) A B) := by
  induction A with
  | nil => intro B p q h; cases B <;> simp_all [boundary]
  | cons x A ih =>
    intro B p q h; cases B with
    | nil => simp at h
    | cons y B => simp only [List.length_cons,Nat.add_right_cancel_iff] at h
                  simp only [boundary,List.zipWith_cons_cons,List.cons.injEq,ih B x y h]
                  cases p <;> cases q <;> cases x <;> cases y <;> decide
private theorem small (A B : List Bool) : (List.zipWith (· ^^ ·) A B).count true ≤
    A.count true+B.count true := by
  induction A generalizing B with
  | nil => simp
  | cons x A ih => cases B with
    | nil => simp
    | cons y B => have h := ih B; cases x <;> cases y <;> simp <;> omega

/-- **Disjoint domino flips from both parents meet exactly at half the edge-syndrome weight.**
For two nonempty equal-length binary words, use their coordinatewise difference as the vertex report.
Each parent may flip at most $t$ adjacent pairs with no shared endpoint within that parent.
A common descendant exists iff the difference has an edge mask with at most $2t$ marked
edges. That mask is unique if it exists. The upper bound is attained by splitting its marks
so that both parent masks obey the disjointness requirement, with sizes differing by at most one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, relative Hamming distance, pp. 132–133; §5.5, random errors, p. 160. Vadhan
defines relative Hamming distance and studies substitution errors. This disjoint adjacent-pair
error model, unique syndrome and radius are proved here. -/
theorem common (z : List Bool) (t : ℕ) :
    let admissible := fun A : List Bool ↦ ∀ i (h : i+1<A.length),¬(A[i]=true ∧ A[i+1]=true)
    ((∃ A B : List Bool,A.length=B.length ∧ admissible A ∧ admissible B ∧ A.count true ≤ t ∧
        B.count true ≤ t ∧ List.zipWith (· ^^ ·) (boundary false A) (boundary false B)=z) ↔
      ∃ S : List Bool,boundary false S=z ∧ S.count true ≤ 2*t) ∧
      Function.Injective (boundary false) := by
  intro admissible
  have len (S : List Bool) (b : Bool) : (half b S).length=S.length := by
    induction S generalizing b with
    | nil => rfl
    | cons x S ih => cases x <;> simp [half,ih]
  have zip (S : List Bool) (b : Bool) : List.zipWith (· ^^ ·) (half b S) (half (!b) S)=S := by
    induction S generalizing b with
    | nil => rfl
    | cons x S ih =>
      cases x <;> cases b <;> apply congrArg (List.cons _)
      all_goals first | exact ih true | exact ih false
  have cnt (S : List Bool) (b : Bool) : (half b S).count true=(S.count true+b.toNat)/2 := by
    induction S generalizing b with
    | nil => cases b <;> decide
    | cons x S ih => cases x <;> cases b <;> simp [half,ih]; omega
  have spaced' (S : List Bool) (b prev : Bool) (no : ¬(prev=true ∧ b=true)) :
      spaced prev (half b S) := by
    induction S generalizing b prev with
    | nil => trivial
    | cons x S ih => cases x <;> cases b <;> cases prev <;> simp [half,spaced,ih]; simp at no
  have use' (A : List Bool) (p) (sp : spaced p A) : admissible A := by
    intro i; induction A generalizing i p with
    | nil => simp
    | cons x A ih =>
      cases i with
      | zero => cases A with
                | nil => simp
                | cons y A => intro _; exact sp.2.1
      | succ i => intro h; exact ih x sp.2 i (by simpa using h)
  refine ⟨⟨?_,?_⟩,fun s l e ↦ inject s _ _ e⟩
  · rintro ⟨A,B,len,_,_,p,q,eq⟩
    rw [linear A B false false len] at eq
    exact ⟨_,eq,by have h := small A B; omega⟩
  · rintro ⟨S,eq,le⟩
    have ll := (len S true).trans (len S false).symm
    refine ⟨half true S,half false S,ll,use' _ false (spaced' _ _ _ (by decide)),
      use' _ false (spaced' _ _ _ (by decide)),?_,?_,?_⟩
    · rw [cnt]; simp; omega
    · rw [cnt]; simp; omega
    · rw [linear _ _ false false ll]; exact (congrArg (boundary false) (zip S true)).trans eq

end MathlibExt.InformationTheory.DisjointDominoErrorRadius
