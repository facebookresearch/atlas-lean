/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Eviction tails in finite hash buckets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan describes
collision avoidance for a static dictionary. This moving recency window and its exact counts
require a uniform full hash table rather than pairwise independence alone.
-/

@[expose] public section
namespace MathlibExt.Probability.BucketRecencyCacheTail
open Finset
variable {K B : Type*} [Fintype K] [Fintype B] [DecidableEq K] [DecidableEq B]

/-- **More recent rivals.** An access to the target clears its set of more-recent keys.
Another key is inserted only if it maps to the target's bucket. Starting just after the
last target access, this is exactly the set ahead of it in most-recent-first order; repeated
accesses to a rival cannot move an extra distinct key ahead.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. The source uses an
address to decide where to look up a key. This state tracks a finite-capacity bucket with
recency-based eviction. -/
def rivals (f : K → B) (a : K) : List K → Finset K
  | [] => ∅
  | j::js => if j=a then ∅ else if f j=f a then insert j (rivals f a js) else rivals f a js

/-- **Exact eviction counts at fixed capacity.** Let $K$ be a finite set of $N$ keys and $B$ a
finite set of $q$ buckets. Fix a target key $a$, a bucket $b$, a natural number $c$ and a
newest-first history of keys that does not contain $a$; let $S$ be its set of distinct keys. In
this model the target counts as evicted from a bucket of capacity $c$ when it has at least $c$
rivals (the set `rivals f a` of the history). The number of functions $f\colon K\to B$ with
$f(a)=b$ and at least $c$ rivals is
$\sum_{T\subseteq S,\ |T|\ge c}(q-1)^{|S|-|T|}\,q^{N-|S|-1}$. This holds for every $c$,
including $c=0$, and for $q=1$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan estimates
collision probability for static dictionary construction. This exact recency-count distribution
is derived for fully random hashing. -/
theorem counts (a : K) (b : B) (js : List K) (absent : a ∉ js) (cap : ℕ) :
    let S := js.toFinset
    let tables := univ.filter (fun f : K → B ↦ f a=b ∧ cap ≤ (rivals f a js).card)
    tables.card=∑ T ∈ S.powerset.filter (fun T ↦ cap ≤ T.card),
      (Fintype.card B-1)^(S.card-T.card)*Fintype.card B^(Fintype.card K-S.card-1) := by
  classical
  intro S tables
  have set (f : K → B) : rivals f a js=S.filter (fun k ↦ f k=f a) := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      have no : a ≠ j ∧ a ∉ js := by simpa using absent
      simp only [S,rivals,ite_eq_right no.1.symm,List.toFinset_cons,filter_insert]
      rw [ih no.2]
  have sub (f : K → B) : rivals f a js ⊆ S := by rw [set]; exact filter_subset ..
  have aS : a ∉ S := by simpa [S] using absent
  let dest := S.powerset.filter (fun T ↦ cap ≤ T.card)
  have maps : Set.MapsTo (fun f : K → B ↦ rivals f a js) (tables : Set (K → B))
      (dest : Set (Finset K)) := by
    intro f hf; exact mem_filter.mpr ⟨mem_powerset.mpr (sub f),(mem_filter.mp hf).2.2⟩
  -- Each subset `T` of `S` is the exact rival set in `(q-1)^(|S|-|T|) * q^(N-|S|-1)` tables
  -- (`q` buckets, `N` keys); summing these disjoint fibres over `|T| ≥ cap` gives the count.
  rw [card_eq_sum_card_fiberwise maps]; apply sum_congr rfl; intro T ht
  have ⟨ts,th⟩ := mem_filter.mp ht; have inc := mem_powerset.mp ts
  let U := insert a S; let V := insert a T
  let choices := fun k : K ↦ if k ∈ V then {b} else if k ∈ S then univ.erase b else univ
  have eq : (tables.filter (fun f ↦ rivals f a js=T))=Fintype.piFinset choices := by
    ext f; simp only [tables,mem_filter,mem_univ,true_and,Fintype.mem_piFinset]; constructor
    · rintro ⟨⟨e,_⟩,z⟩ k; rw [set,e] at z
      by_cases v : k ∈ V
      · rw [show choices k={b} from ite_eq_left v,mem_singleton]; rcases mem_insert.mp v with rfl|t
        · exact e
        · have t' : k ∈ S.filter (fun k ↦ f k=b) := z.symm ▸ t
          exact (mem_filter.mp t').2
      · rw [show choices k=_ from ite_eq_right v]; by_cases s : k ∈ S
        · rw [ite_eq_left s,mem_erase]; refine ⟨?_,mem_univ _⟩; intro h; apply v
          exact mem_insert_of_mem (z ▸ mem_filter.mpr ⟨s,h⟩)
        · simp [s]
    · intro ok; have e := ok a
      rw [show choices a={b} from ite_eq_left (mem_insert_self ..),mem_singleton] at e
      have z : rivals f a js=T := by
        rw [set,e]; ext k; simp only [mem_filter]; by_cases t : k ∈ T
        · have o := ok k
          rw [show choices k={b} from ite_eq_left (mem_insert_of_mem t),mem_singleton] at o
          exact iff_of_true ⟨inc t,o⟩ t
        · refine iff_of_false (fun ⟨s,hit⟩ ↦ ?_) t; have v : k ∉ V := by
            intro z; rcases mem_insert.mp z with rfl|z; · exact aS s
            · exact t z
          have o := ok k
          rw [show choices k=univ.erase b from (ite_eq_right v).trans (ite_eq_left s)] at o
          exact (mem_erase.mp o).1 hit
      exact ⟨⟨e,z ▸ th⟩,z⟩
  rw [eq,Fintype.card_piFinset]; have rel : V ⊆ U := insert_subset_insert a inc
  rw [← prod_mul_prod_compl U,← prod_sdiff rel]
  have vprod : (∏ k ∈ V,(choices k).card)=1 := prod_eq_one fun k hk ↦ by simp [choices,hk]
  have diff k (h : k ∈ U \ V) : choices k=univ.erase b := by
    obtain ⟨l,r⟩ := mem_sdiff.mp h; rw [show choices k=_ from ite_eq_right r]; apply ite_eq_left
    rcases mem_insert.mp l with rfl|s; · exact False.elim (r (mem_insert_self ..))
    · exact s
  have out k (h : k ∈ Uᶜ) : choices k=univ := by
    have n := mem_compl.mp h; have v : k ∉ V := fun m ↦ n (rel m)
    have s : k ∉ S := fun m ↦ n (mem_insert_of_mem m); simp [choices,v,s]
  rw [vprod,mul_one,prod_congr rfl (fun k hk ↦ congrArg Finset.card (diff k hk)),prod_const,
    prod_congr rfl (fun k hk ↦ congrArg Finset.card (out k hk)),prod_const]
  rw [card_sdiff_of_subset rel,card_compl]
  have cu : U.card=S.card+1 := card_insert_of_notMem aS
  have cv : V.card=T.card+1 := card_insert_of_notMem (fun e ↦ aS (inc e))
  simp only [cu,cv,Nat.add_sub_add_right,card_univ,card_erase_of_mem (mem_univ b)]
  rw [Nat.sub_add_eq]

end MathlibExt.Probability.BucketRecencyCacheTail
