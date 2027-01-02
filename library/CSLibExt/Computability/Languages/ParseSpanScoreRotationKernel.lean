/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-! # Which span tolls have the same total on every parse? -/

@[expose] public section
namespace SpanToll

/-- **A bracketing of a half-open leaf span splits it into two adjacent nonempty child spans.**
The leaf constructor occupies exactly one position. Both children are ordered.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
full binary parse shapes. The endpoints are local. Defined here. -/
inductive Tree : Nat → Nat → Type where
  | leaf (a : Nat) : Tree a (a+1)
  | fork {a b c : Nat} : Tree a b → Tree b c → Tree a c

/-- **Each fork pays the toll for its entire span, while a single leaf contributes zero.**
Signed tolls include the entrywise difference of two candidate scoring tables.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
full binary parse shapes. The span score is local. Defined here. -/
def cost (w : Nat → Nat → Int) {a b : Nat} : Tree a b → Int
  | .leaf _ => 0 | .fork l r => w a b+cost w l+cost w r

private theorem ordered {a b} (t : Tree a b) : a < b := by
  induction t with | leaf => omega | fork _ _ l r => omega

private theorem available {a b : Nat} (le : a < b) : Nonempty (Tree a b) := by
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ b from le); subst b
  induction d with
  | zero => exact ⟨.leaf _⟩
  | succ d ih => obtain ⟨t⟩ := ih (by omega); exact ⟨.fork t (.leaf _)⟩

private theorem sum_inside (w : Nat → Nat → Int) (c : Int) {a b} (t : Tree a b)
    (h : ∀ x y, a ≤ x → x + 2 ≤ y → y ≤ b → w x y = c) :
    cost w t=((b : Int)-a-1)*c := by
  induction t with
  | leaf i => simp [cost]
  | @fork a k b l r il ir =>
    have al := ordered l; have kb := ordered r
    rw [cost,h _ _ le_rfl (by omega) le_rfl,il (fun x y lo sz hi => h _ _ lo sz (by omega)),
      ir (fun x y lo sz hi => h _ _ (by omega) sz hi)]; ring

/-- **A span score is invisible to rebracketing exactly when all proper internal spans cost alike.**
Assume the word has $n ≥ 2$ leaves. The root toll is unrestricted. The common total is that
toll plus the proper-span toll once for each of the other forks. Singletons and intervals
outside the given word are never inspected. Apply the criterion to signed score differences to
test whether two tables differ by a bracketing-independent offset.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
full binary parse shapes. The classification by rotations is local. Proved here. -/
theorem kernel (w : Nat → Nat → Int) {n : Nat} (size : 2 ≤ n) :
    let flat := fun c : Int => ∀ a b, a+2 ≤ b → b ≤ n → (0 < a ∨ b < n) → w a b=c
    ((∀ t u : Tree 0 n,cost w t=cost w u) ↔ ∃ c,flat c) ∧
      ∀ c,flat c → ∀ t : Tree 0 n,cost w t=w 0 n+((n : Int)-2)*c := by
  intro flat
  have eval (c : Int) (h : flat c) (t : Tree 0 n) : cost w t=w 0 n+((n : Int)-2)*c := by
    cases t with
    | leaf => omega
    | @fork _ k _ l r =>
      have lo := ordered l; have hi := ordered r
      rw [cost,sum_inside w c l (fun x y _ s hy => h x y s (by omega) (by omega)),
        sum_inside w c r (fun x y hx s hy => h x y s hy (by omega))]
      push_cast; ring
  refine ⟨⟨?_,?_⟩,eval⟩
  · intro uniform
    have inner {a b} (bn : b ≤ n) (t u : Tree a b) : cost w t=cost w u := by
      have extend {k} (l r : Tree 0 k) (kn : k ≤ n) : cost w l=cost w r := by
        obtain rfl|lt := eq_or_lt_of_le kn
        · exact uniform l r
        · obtain ⟨v⟩ := available lt; have h := uniform (.fork l v) (.fork r v)
          simp [cost] at h; omega
      by_cases z : a=0
      · subst a; exact extend t u bn
      · obtain ⟨v⟩ := available (show 0 < a by omega)
        have eq := extend (.fork v t) (.fork v u) bn; simp [cost] at eq; omega
    have rotate {a b c d : Nat} (ab : a < b) (bc : b < c) (cd : c < d) (bound : d ≤ n) :
        w a c=w b d := by
      obtain ⟨l⟩ := available ab; obtain ⟨m⟩ := available bc; obtain ⟨r⟩ := available cd
      have e := inner bound (.fork (.fork l m) r) (.fork l (.fork m r))
      simp only [cost] at e; omega
    have two (i : Nat) (h : i+2 ≤ n) : w i (i+2)=w 0 2 := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have e := @rotate i (i+1) (i+2) (i+3) (by omega) (by omega) (by omega) (by omega)
        exact e.symm.trans (ih (by omega))
    have proper (a b : Nat) (sz : a+2 ≤ b) (hi : b ≤ n) (small : 0 < a ∨ b < n) : w a b=w 0 2 := by
      by_cases right : b < n
      · have rot := @rotate a (b-1) b (b+1) (by omega) (by omega) (by omega) (by omega)
        rw [rot,show b+1=b-1+2 by omega]; apply two; omega
      · have rot := @rotate (a-1) a (a+1) b (by omega) (by omega) (by omega) hi
        rw [←rot,show a+1=a-1+2 by omega]; apply two; omega
    exact ⟨w 0 2,proper⟩
  · rintro ⟨c,h⟩ t u; exact (eval c h t).trans (eval c h u).symm

end SpanToll
