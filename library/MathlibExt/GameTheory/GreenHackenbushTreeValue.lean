/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SpragueGrundyValues
import Batteries.Data.Nat.Bitwise.Lemmas
import Mathlib.Data.Nat.Bitwise

/-!
# Green Hackenbush on finite rooted trees

A first-child/next-sibling encoding gives finite trees with arbitrarily many children. A cut
removes one supporting edge along with the entire subtree it supported. Normal play ends when
there are no edges. All equivalences below concern game values, not isomorphism of trees.
-/

@[expose] public section

namespace MathlibExt.GameTheory.GreenHackenbush

open MetaMathlibExt MetaMathlibExt.SpragueGrundy

/-- **Branches at a root.** `bare` has no edges. In `branch t r`, one new edge supports the
forest $t$ at its far endpoint; the remaining branches $r$ start at the original root. Thus a
sequence of siblings is not a chain of supporting edges.

Source: Andrew Beveridge, [*Impartial Games*, §4.2](https://mathbeveridge.github.io/games/hack-lumberjack.html),
author's online textbook, accessed 10 December 2026, Theorem 4.2.4; ordered forest encoding
used here for the rooted-tree game. -/
inductive Forest where
  | bare
  | branch (above rest : Forest)
  deriving DecidableEq, Repr

namespace Forest

/-- **Edges still attached.** The edge count of `branch t r` includes its new supporting edge
as well as all edges in $t$ and $r$.

Source: Andrew Beveridge, [*Impartial Games*, §4.2](https://mathbeveridge.github.io/games/hack-lumberjack.html),
author's online textbook, accessed 10 December 2026, move rule; termination measure used here. -/
def edges : Forest → ℕ
  | bare => 0
  | branch t r => t.edges + r.edges + 1

/-- **Legal cuts.** A cut in `branch t r` either removes the supporting edge and all of $t$,
cuts an edge inside $t$ while retaining its support, or cuts in the sibling forest $r$.
The bare root has no move.

Source: Andrew Beveridge, [*Impartial Games*, §4.2](https://mathbeveridge.github.io/games/hack-lumberjack.html),
author's online textbook, accessed 10 December 2026, Lumberjack rules preceding Figure 4.2.1. -/
def cuts : Forest → Finset Forest
  | bare => ∅
  | branch t r => insert r ((cuts t).image (fun u => branch u r) ∪ (cuts r).image (branch t))

/-- **Decreasing edge count.** Every legal cut leaves strictly fewer edges connected to the
root, whether or not any descendants fall with the selected edge.

Source: Andrew Beveridge, [*Impartial Games*, §4.2](https://mathbeveridge.github.io/games/hack-lumberjack.html),
author's online textbook, accessed 10 December 2026, move rule; termination proved here. -/
theorem edges_lt_of_cut (p q : Forest) (hq : q ∈ p.cuts) : q.edges < p.edges := by
  induction p generalizing q with
  | bare => simp [cuts] at hq
  | branch t r ht hr =>
    simp only [cuts, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hq
    rcases hq with rfl | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · simp only [edges]; omega
    · have := ht u hu; simp only [edges]; omega
    · have := hr u hu; simp only [edges]; omega

/-- **Normal-play forest game.** Starting at $p$, either player may choose any of its legal
cuts. Whoever is faced with the bare root has no move and loses.

Source: Andrew Beveridge, [*Impartial Games*, §4.2](https://mathbeveridge.github.io/games/hack-lumberjack.html),
author's online textbook, accessed 10 December 2026, rules of Lumberjack. -/
def game (p : Forest) : ImpartialGame where
  Pos := Forest
  eqDec := inferInstance
  moves := cuts
  rank := edges
  rank_lt := edges_lt_of_cut
  start := p

/-- **Bottom-up evaluation.** The bare root is assigned $0$. The first branch contributes one
plus the evaluation above its supporting edge; combine that number with the evaluation of
the remaining branches by bitwise exclusive or.

Source: Andrew Beveridge, [*Impartial Games*, §4.2](https://mathbeveridge.github.io/games/hack-lumberjack.html),
author's online textbook, accessed 10 December 2026, Theorem 4.2.4 and its tree evaluation. -/
def value : Forest → ℕ
  | bare => 0
  | branch t r => (value t + 1) ^^^ value r

/-- **Least excluded cut value.** Among the numbers obtained by evaluating actual one-edge
cuts from $p$, the number $v=\operatorname{value}(p)$ is absent, and every natural number
below $v$ occurs. Hence $v$ is the least excluded value (mex), including at the bare root.

Source: Andrew Beveridge, [*Impartial Games*, §4.2](https://mathbeveridge.github.io/games/hack-lumberjack.html),
author's online textbook, accessed 10 December 2026, Theorem 4.2.4; the recursive calculation
is verified here against the legal cuts. -/
theorem value_mex (p : Forest) : (∀ q ∈ p.cuts, q.value ≠ p.value) ∧
    ∀ m < p.value, ∃ q ∈ p.cuts, q.value = m := by
  induction p with
  | bare => simp [cuts, value]
  | branch t r ht hr =>
    constructor
    · intro q hq
      simp only [cuts, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hq
      rcases hq with he | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · subst q
        intro h
        have he : 0 ^^^ r.value = (t.value + 1) ^^^ r.value := (Nat.zero_xor _).trans h
        exact (Nat.succ_ne_zero _ (Nat.xor_left_inj.mp he).symm)
      · exact fun h => ht.1 u hu (Nat.succ.inj (Nat.xor_left_inj.mp h))
      · exact fun h => hr.1 u hu (Nat.xor_right_inj.mp h)
    · intro m hm
      rcases Nat.lt_xor_cases hm with h | h
      · generalize he : m ^^^ r.value = k at h
        have hval : k ^^^ r.value = m := he ▸ Nat.xor_xor_cancel_right m r.value
        cases k with
        | zero => exact ⟨r, Finset.mem_insert_self .., (Nat.zero_xor _).symm.trans hval⟩
        | succ k =>
          obtain ⟨u, hu, hv⟩ := ht.2 k (Nat.lt_of_succ_lt_succ h)
          refine ⟨branch u r, ?_, ?_⟩
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu))
          · simpa only [value, hv] using hval
      · obtain ⟨u, hu, hv⟩ := hr.2 _ h
        refine ⟨branch t u, ?_, ?_⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))
        · rw [value, hv, Nat.xor_comm m _, Nat.xor_xor_cancel_left]

/-- **Nim heap equivalent to a rooted green forest.** Every finite forest $p$ in the cut game
has the same normal-play outcome as the Nim heap of size $\operatorname{value}(p)$ after
adding any other impartial game as a disjunctive summand. Each supporting edge adds one before
its branch is combined with its siblings by XOR.

Source: Andrew Beveridge, [*Impartial Games*, §4.2](https://mathbeveridge.github.io/games/hack-lumberjack.html),
author's online textbook, accessed 10 December 2026, Theorem 4.2.4 and §4.3, rooted trees only. -/
theorem equiv_nimHeap_value (p : Forest) : SpragueGrundy.Equiv p.game (nimHeap p.value) := by
  obtain ⟨n, hn⟩ := sprague_grundy p.game
  obtain ⟨avoid, reach⟩ := spragueGrundyValue_eq_mex_options p.game n hn
  suffices p.value = n by rwa [this]
  rcases lt_trichotomy p.value n with h | h | h
  · obtain ⟨q, hq, he⟩ := reach _ h
    have ih := equiv_nimHeap_value q
    have hv := (equiv_nimHeap_iff_eq_of_equiv_nimHeap ih p.value).mp he
    exact ((value_mex p).1 q hq hv.symm).elim
  · exact h
  · obtain ⟨q, hq, he⟩ := (value_mex p).2 n h
    have ih := equiv_nimHeap_value q
    exact (avoid q hq (he ▸ ih)).elim
termination_by p.edges
decreasing_by all_goals exact edges_lt_of_cut p q hq

/-- **Straight stalk.** The forest $\operatorname{stalk}(n)$ consists of a single path with
$n$ edges rising from the root; at length zero only the root remains.

Source: Andrew Beveridge, [*Impartial Games*, §4.3](https://mathbeveridge.github.io/games/hack-tuft.html),
author's online textbook, accessed 10 December 2026, Lemma 4.3.1. -/
def stalk : ℕ → Forest
  | 0 => bare
  | n + 1 => branch (stalk n) bare

private lemma value_stalk (n : ℕ) : (stalk n).value = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [stalk, value, ih]

/-- **Tuft of stalks.** The natural numbers in $L$ specify the lengths of paths that meet at
one root. A zero length contributes no edge.

Source: Andrew Beveridge, [*Impartial Games*, §4.3](https://mathbeveridge.github.io/games/hack-tuft.html),
author's online textbook, accessed 10 December 2026, Lemma 4.3.1. -/
def tuft : List ℕ → Forest
  | [] => bare
  | 0 :: l => tuft l
  | (n + 1) :: l => branch (stalk n) (tuft l)

private lemma value_tuft (l : List ℕ) : (tuft l).value = l.foldr Nat.xor 0 := by
  induction l with
  | nil => rfl
  | cons n l ih => cases n <;> simp [tuft, value, value_stalk, ih, Nat.zero_xor]

/-- **Attachment contexts.** A hole stands for branches at a vertex. Each constructor embeds
the hole either above a new edge with fixed siblings, or among siblings beside a fixed branch.

Source: Andrew Beveridge, [*Impartial Games*, §4.3](https://mathbeveridge.github.io/games/hack-tuft.html),
author's online textbook, accessed 10 December 2026, attachment in the proof of Theorem 4.2.4;
the context representation is defined here. -/
inductive Context where
  | hole
  | above (inner : Context) (rest : Forest)
  | beside (top : Forest) (inner : Context)

/-- **Filling an attachment site.** Insert forest $t$ at the hole of context $C$, keeping every
support and sibling specified by $C$.

Source: Andrew Beveridge, [*Impartial Games*, §4.3](https://mathbeveridge.github.io/games/hack-tuft.html),
author's online textbook, accessed 10 December 2026, tree attachment; notation used here. -/
def Context.fill : Context → Forest → Forest
  | .hole, t => t
  | .above C r, t => branch (C.fill t) r
  | .beside u C, t => branch u (C.fill t)

private lemma Context.value_fill (C : Context) {p q : Forest} (h : p.value = q.value) :
    (C.fill p).value = (C.fill q).value := by
  induction C with
  | hole => exact h
  | above C r ih => simp only [Context.fill, value, ih]
  | beside u C ih => simp only [Context.fill, value, ih]

/-- **Colon reduction for a tree attachment.** In any rooted-forest context $C$, replacing the
attached forest $p$ by a straight stalk of length $\operatorname{value}(p)$ preserves its
normal-play equivalence class. The context may place the attachment above other green edges.

Source: Harshil Nukala, [*On the Green Jungle and the Purple Mountain*](https://simonrs.com/eulercircle/cgt2024/harshil-hackenbush.pdf),
Euler Circle expository manuscript dated 15 December 2024, Proposition 2.9, p. 6; only the
rooted-tree instance of the stated graph principle is proved here. -/
theorem equiv_replace_by_stalk (C : Context) (p : Forest) :
    SpragueGrundy.Equiv (C.fill p).game (C.fill (stalk p.value)).game := by
  have h := C.value_fill (p := p) (value_stalk p.value).symm
  intro K
  exact (equiv_nimHeap_value _ K).trans (h ▸ (equiv_nimHeap_value _ K).symm)

/-- **Tuft Principle in a rooted tree.** In any attachment context $C$, replace the paths
specified by $L$ with one stalk whose length is the XOR of those path lengths (zero for an
empty list). The resulting games remain indistinguishable under every disjunctive sum.

Source: Andrew Beveridge, [*Impartial Games*, §4.2](https://mathbeveridge.github.io/games/hack-lumberjack.html),
author's online textbook, accessed 10 December 2026, Theorem 4.2.4 and its proof in §4.3;
no identification of vertices in cyclic graphs is asserted. -/
theorem equiv_replace_tuft (C : Context) (l : List ℕ) :
    SpragueGrundy.Equiv (C.fill (tuft l)).game (C.fill (stalk (l.foldr Nat.xor 0))).game := by
  simpa only [value_tuft] using equiv_replace_by_stalk C (tuft l)

end Forest

end MathlibExt.GameTheory.GreenHackenbush
