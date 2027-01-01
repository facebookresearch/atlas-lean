/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Nat.Choose.Basic
public import MathlibExt.Complexity.AdaptiveCoinUnreadSuffixFibers
import Mathlib.Tactic

/-! # When an odd-size majority is decided -/

@[expose] public section
namespace VoteClinch

/-- **Generate the binary prefixes containing exactly a prescribed number of winning votes.**
The two counters give the numbers of winner and opponent votes separately. They remain
distinct even when one is zero. Prefix order is retained rather than just its count.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.1, Theorem 7.10, p. 122, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The theorem's majority vote over repeated runs motivates this construction, which is defined
here; the source does not enumerate such prefixes. -/
def prefixes (b : Bool) : Nat → Nat → List (List Bool)
  | 0,n => [List.replicate n (!b)] | m+1,0 => [List.replicate (m+1) b]
  | m+1,n+1 => (prefixes b m (n+1)).map (b::·) ++ (prefixes b (m+1) n).map ((!b)::·)

/-- **List the possible tails of unexamined votes of the indicated length.**
`tails n` lists all Boolean words of length $n$; it is the list `UnreadCoins.tapes n` of all binary
tapes of that length.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.1, Theorem 7.10, p. 122, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The theorem's majority vote over repeated runs motivates this list. It is a finite expansion
over possible remaining outcomes, not a probability law. -/
abbrev tails : Nat → List (List Bool) := UnreadCoins.tapes

/-- **A partial vote word forces its side exactly when it already contains the majority quota.**
For an odd target total, consider all completions, including the all-opposition tail.
This last completion is enough to show necessity; adding votes never decreases a count.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.1, Theorem 7.10, p. 122, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The theorem's majority vote over a fixed number of runs motivates this criterion; the source
does not stop early, and the criterion is proved here. -/
theorem forced (b : Bool) (w : List Bool) (h : Nat) (fits : w.length ≤ 2 * h + 1) :
    (∀ v : List Bool, (w++v).length=2*h+1 → h<(w++v).count b) ↔ h<w.count b := by
  constructor
  · intro allV; have cap : (w++List.replicate (2*h+1-w.length) (!b)).length=2*h+1 := by
      simp; omega
    have gt := allV _ cap; cases b <;> simpa [List.count_replicate] using gt
  · intro gt v _; rw [List.count_append]; omega

/-- **The exact decisive-vote census is binomial times the number of arbitrary continuations.**
For $2h+1$ total votes and a fixed winning bit, choose the $h$ earlier matching votes
among $h+j$ slots and put the decisive matching vote immediately after them, with $j≤h$.
The words obtained are exactly those of length $2h+1$ with exactly $h$ votes for the winning
bit among the first $h+j$ and that bit at position $h+j+1$; the suffix of $h-j$ votes is
arbitrary. The enumeration counts vote strings, not a distributional
assumption about the randomized routine.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.1, Theorem 7.10, p. 122, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source takes a majority over repeated trials.

The prefix characterization and the binomial factor are the classical negative binomial count:
see the Wikipedia article "Negative binomial distribution", section "Probability mass function".
The factor $2^{h-j}$ for the free suffix is derived here, with positions counted starting at one.
-/
theorem clock (b : Bool) (h j : Nat) (lim : j ≤ h) :
    let t := h+j
    let xs := (prefixes b h j).flatMap (fun u => (tails (h-j)).map (fun v => u++b::v))
    xs.Nodup ∧ xs.length=t.choose h*2^(h-j) ∧ ∀ w, w ∈ xs ↔
      w.length=2*h+1 ∧ (w.take t).count b=h ∧ w[t]?=some b := by
  have total (u : List Bool) : u.count b+u.count (!b)=u.length := by
    induction u with | nil => rfl | cons a u ih => cases a <;> cases b <;> simp_all <;> omega
  have pure' (w : List Bool) (a : Bool) (n : Nat) :
      w=List.replicate n a ↔ w.count a=n ∧ w.count (!a)=0 := by
    induction w generalizing n with
    | nil => cases n <;> simp
    | cons c w ih => cases a <;> cases c <;> cases n <;> simp_all [List.replicate_succ]
  have pre (m n : Nat) : (prefixes b m n).Nodup ∧ (prefixes b m n).length=(m+n).choose m ∧
      ∀ w, w ∈ prefixes b m n ↔ w.count b=m ∧ w.count (!b)=n := by
    induction m,n using prefixes.induct with
    | case1 n => cases b <;> simp [prefixes,pure',and_comm]
    | case2 m => cases b <;> simp [prefixes,pure']
    | case3 m n ih jh =>
      obtain ⟨dn,sz,mem⟩ := ih; obtain ⟨en,ez,jem⟩ := jh
      refine ⟨?_,?_,?_⟩
      · cases b <;> simp [prefixes,List.nodup_append,List.Nodup.map List.cons_injective,dn,en]
      · simp only [prefixes,List.length_append,List.length_map,sz,ez]
        rw [show m+1+n=m+(n+1) by omega,show m+1+(n+1)=(m+(n+1))+1 by omega]
        exact (Nat.choose_succ_succ ..).symm
      · intro w; cases w with | nil => simp [prefixes] | cons c w => cases b <;> cases c <;>
          simp_all [prefixes]
  have post (n : Nat) : (tails n).Nodup ∧ (tails n).length=2^n ∧ ∀ w, w ∈ tails n ↔ w.length=n := by
    induction n with
    | zero => simp [UnreadCoins.tapes]
    | succ n ih =>
      refine ⟨by simp [UnreadCoins.tapes,List.nodup_append,List.Nodup.map List.cons_injective,ih.1],
        by simp [UnreadCoins.tapes,ih.2.1,pow_succ]; omega,?_⟩
      intro w; cases w with
        | nil => simp [UnreadCoins.tapes]
        | cons c w => cases c <;> simp [UnreadCoins.tapes,ih.2.2]
  intro t xs
  have plen (u) (m : u ∈ prefixes b h j) : u.length=t := by
    obtain ⟨p,q⟩ := ((pre ..).2.2 u).1 m; dsimp [t]; have := total u; omega
  have recover (u v : List Bool) (le : u.length=t) :
      (u++b::v).take t=u ∧ (u++b::v).drop (t+1)=v ∧ (u++b::v)[t]?=some b := by
    rw [←le]; simp [List.drop_append]
  refine ⟨?_,?_,?_⟩
  · apply List.nodup_flatMap.mpr; constructor
    · intro u _; apply (post _).1.map; intro x y eq; simpa using eq
    · apply (pre h j).1.imp_of_mem
      intro u v hu hv ne w x y
      obtain ⟨p,_,ep⟩ := List.mem_map.mp x; obtain ⟨q,_,eq⟩ := List.mem_map.mp y
      have both := congrArg (List.take t) (ep.trans eq.symm)
      rw [(recover _ _ (plen u hu)).1,(recover _ _ (plen v hv)).1] at both; exact ne both
  · simp [xs,List.length_flatMap,(post _).2.1,(pre h j).2.1,t]
  · intro w; constructor
    · rintro e; obtain ⟨u,hu,rest⟩ := List.mem_flatMap.mp e
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp rest
      have ⟨a,c,d⟩ := recover u v (plen u hu); have := ((post _).2.2 v).1 hv
      refine ⟨by simp; have := plen u hu; dsimp [t] at *; omega,
        by rw [a]; exact (((pre ..).2.2 u).1 hu).1,d⟩
    · rintro ⟨len,c,atB⟩; have le : t≤w.length := by dsimp [t]; omega
      have piece := List.take_append_drop t w; cases eq : w.drop t with
      | nil => have := congrArg List.length eq; simp at this; dsimp [t] at *; omega
      | cons a v =>
        have head : a=b := by
          have := congrArg List.head? eq; simpa [List.head?_drop,atB] using this.symm
        subst a; rw [eq] at piece; apply List.mem_flatMap.mpr
        refine ⟨w.take t,?_,List.mem_map.mpr ⟨v,?_,piece⟩⟩
        · apply ((pre ..).2.2 _).2; refine ⟨c,?_⟩
          have := total (w.take t); simp [min_eq_left le] at this; omega
        · apply ((post _).2.2 _).2
          have := congrArg List.length eq; simp at this; dsimp [t] at *; omega

end VoteClinch
