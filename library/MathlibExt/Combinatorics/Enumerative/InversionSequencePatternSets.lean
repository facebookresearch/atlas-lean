/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Hom.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.TakeWhile
public import Mathlib.Data.List.Triplewise
import Mathlib.Tactic.FinCases

/-!
# Pattern avoidance in inversion sequences

We define containment, avoidance counts and generating functions for length-three patterns, and
prove that exchanging `101` and `110` alongside `000`, `010`, `100` and `120` preserves the counts.

## References

* Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24 (2024),
  Article A76, pp. 1–112, Introduction and Theorem 4.
-/

namespace MetaMathlibExt

open PowerSeries

@[expose] public section

/-- **Containment of a length-3 pattern.** A sequence $e = e_0 e_1 \cdots e_{n-1}$ of natural
numbers contains the length-3 pattern $p = p_0 p_1 p_2$ of natural numbers when there are
positions $i_0 < i_1 < i_2$ in $\{0, \dots, n - 1\}$ such that, for all $a, b \in \{0, 1, 2\}$,
$e_{i_a} < e_{i_b}$ if and only if $p_a < p_b$; that is, the subsequence $e_{i_0} e_{i_1} e_{i_2}$
is order-isomorphic to $p$.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Introduction. -/
def InvSeqContainsPattern {n : ℕ} (e : Fin n → ℕ) (p : Fin 3 → ℕ) : Prop :=
  ∃ f : Fin 3 ↪o Fin n, ∀ a b, e (f a) < e (f b) ↔ p a < p b

/-- The triple `(x, y, z)` is order-isomorphic to the length-three pattern `p`: all strict
comparisons between positions agree, including when some of the entries are equal. -/
def InvSeqPatternSameOrder (x y z : ℕ) (p : Fin 3 → ℕ) : Prop :=
  ∀ i j, (![x, y, z] : Fin 3 → ℕ) i < ![x, y, z] j ↔ p i < p j

/-- A triple has the same order as `p` exactly when all six directed comparisons between
its distinct positions agree with the corresponding comparisons in `p`. -/
theorem invSeqPatternSameOrder_iff {x y z : ℕ} {p : Fin 3 → ℕ} :
    InvSeqPatternSameOrder x y z p ↔
      (x < y ↔ p 0 < p 1) ∧ (x < z ↔ p 0 < p 2) ∧
      (y < x ↔ p 1 < p 0) ∧ (y < z ↔ p 1 < p 2) ∧
      (z < x ↔ p 2 < p 0) ∧ (z < y ↔ p 2 < p 1) := by
  simp [InvSeqPatternSameOrder, Fin.forall_fin_succ, and_assoc]

/-- A sequence contains a length-three pattern if and only if some three strictly increasing
indices select entries that have the same order as the pattern. -/
theorem invSeqContainsPattern_iff_exists_indices {n : ℕ} (e : Fin n → ℕ) (p : Fin 3 → ℕ) :
    InvSeqContainsPattern e p ↔
      ∃ (i j k : Fin n), i < j ∧ j < k ∧ InvSeqPatternSameOrder (e i) (e j) (e k) p := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f 0, f 1, f 2, f.strictMono (by decide), f.strictMono (by decide), ?_⟩
    have hval (i : Fin 3) : ![e (f 0), e (f 1), e (f 2)] i = e (f i) := by
      fin_cases i <;> rfl
    simpa only [InvSeqPatternSameOrder, hval] using hf
  · rintro ⟨i, j, k, hij, hjk, hs⟩
    let f : Fin 3 → Fin n := ![i, j, k]
    have hmono : StrictMono f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab
      · exact hij
      · exact hij.trans hjk
      · exact hjk
    refine ⟨OrderEmbedding.ofStrictMono f hmono, ?_⟩
    have hval (a : Fin 3) : ![e i, e j, e k] a = e (f a) := by
      fin_cases a <;> rfl
    change ∀ a b, e (f a) < e (f b) ↔ p a < p b
    simpa only [InvSeqPatternSameOrder, hval] using hs

/-- **Avoidance as a condition on triples.** Let `R` be a relation on triples of natural numbers
that holds exactly when the triple has the same order as no pattern in `S`. Then a sequence `e`
avoids every pattern in `S` if and only if `R` holds for every three entries of `e` taken in
order. -/
theorem triplewise_ofFn_iff_forall_not_invSeqContainsPattern {R : ℕ → ℕ → ℕ → Prop}
    {S : Set (Fin 3 → ℕ)} (hR : ∀ x y z, R x y z ↔ ∀ p ∈ S, ¬ InvSeqPatternSameOrder x y z p)
    {n : ℕ} (e : Fin n → ℕ) :
    (List.ofFn e).Triplewise R ↔ ∀ p ∈ S, ¬ InvSeqContainsPattern e p := by
  rw [List.triplewise_iff_getElem]
  constructor
  · intro h p hp hc
    obtain ⟨i, j, k, hij, hjk, hs⟩ := (invSeqContainsPattern_iff_exists_indices e p).mp hc
    have ht : R (e i) (e j) (e k) := by
      simpa using h i.val j.val k.val hij hjk (by simp)
    exact (hR ..).mp ht p hp hs
  · intro h i j k hij hjk hk
    have hk' : k < n := by simpa using hk
    simpa using (hR (e ⟨i, by omega⟩) (e ⟨j, by omega⟩) (e ⟨k, hk'⟩)).mpr fun p hp hs =>
      h p hp ((invSeqContainsPattern_iff_exists_indices e p).mpr
        ⟨⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, hk'⟩, hij, hjk, hs⟩)

/-- **Short sequences contain no length-3 pattern.** If $n < 3$, then no sequence
$e_0 e_1 \cdots e_{n-1}$ of natural numbers contains a length-3 pattern $p$.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Introduction. -/
theorem not_invSeqContainsPattern_of_lt {n : ℕ} (hn : n < 3) (e : Fin n → ℕ)
    (p : Fin 3 → ℕ) : ¬ InvSeqContainsPattern e p := by
  rintro ⟨f, -⟩
  have := Fintype.card_le_of_embedding f.toEmbedding
  simp at this
  omega

/-- **Number of inversion sequences avoiding a set of patterns.** An inversion sequence of length
$n$ is a sequence $e = e_0 e_1 \cdots e_{n-1}$ of natural numbers with $e_i \le i$ for every $i$.
It contains a length-3 pattern $p = p_0 p_1 p_2$ (a triple of natural numbers) when some
subsequence $e_a e_b e_c$ with $a < b < c$ is order-isomorphic to $p$. For a set $B$ of length-3
patterns, $|I_n(B)|$ is the number of inversion sequences of length $n$ that contain no pattern
of $B$.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Introduction. -/
noncomputable def invSeqAvoidCount (B : Set (Fin 3 → ℕ)) (n : ℕ) : ℕ :=
  Nat.card {e : Fin n → ℕ // (∀ i, e i ≤ i) ∧ ∀ p ∈ B, ¬ InvSeqContainsPattern e p}

/-- **One inversion sequence of length one.** For every set $B$ of length-3 patterns, the number
$|I_1(B)|$ of inversion sequences of length one that avoid every pattern in $B$ equals $1$: the
only inversion sequence of length one is $0$, and it avoids every length-3 pattern.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Introduction. -/
theorem invSeqAvoidCount_one (B : Set (Fin 3 → ℕ)) : invSeqAvoidCount B 1 = 1 := by
  rw [invSeqAvoidCount, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun e e' => Subtype.ext (funext fun i => ?_)⟩, ⟨⟨fun _ => 0, ?_⟩⟩⟩
  · have h := e.2.1 i
    have h' := e'.2.1 i
    have hi : (i : ℕ) = 0 := by omega
    omega
  · exact ⟨fun i => Nat.zero_le _, fun p _ => not_invSeqContainsPattern_of_lt (by omega) _ p⟩

/-- **Generating function of inversion sequences avoiding a set of patterns.** For a set $B$ of
length-3 patterns, $F_B(x) = \sum_{n \ge 1} |I_n(B)| x^n$ is the formal power series in
$\mathbb{Q}[[x]]$ with constant coefficient $0$ whose coefficient of $x^n$, for $n \ge 1$, is the
number $|I_n(B)|$ of inversion sequences of length $n$ that avoid every pattern in $B$.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Section 2. -/
noncomputable def invSeqAvoidGF (B : Set (Fin 3 → ℕ)) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (invSeqAvoidCount B n : ℚ)

/-- **Coefficients of the generating function of pattern-avoiding inversion sequences.** For
every set $B$ of length-3 patterns and every $n \ge 0$, the generating function
$F_B(x) = \sum_{m \ge 1} |I_m(B)| x^m \in \mathbb{Q}[[x]]$ has constant coefficient $0$, and its
coefficient of $x^{n+1}$ is $|I_{n+1}(B)|$, the number of inversion sequences of length $n + 1$
that avoid every pattern in $B$.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Section 2. -/
theorem coeff_invSeqAvoidGF (B : Set (Fin 3 → ℕ)) (n : ℕ) :
    coeff 0 (invSeqAvoidGF B) = 0 ∧
      coeff (n + 1) (invSeqAvoidGF B) = (invSeqAvoidCount B (n + 1) : ℚ) := by
  simp [invSeqAvoidGF]

end

public theorem invSeqBounded_append {m : ℕ} {p q : List ℕ} :
    (∀ i (hi : i < (p ++ q).length), (p ++ q)[i] ≤ m + i) ↔
      (∀ i (hi : i < p.length), p[i] ≤ m + i) ∧
      (∀ i (hi : i < q.length), q[i] ≤ m + p.length + i) := by
  constructor
  · intro h
    constructor
    · intro i hi
      have hb := h i (by simp; omega)
      rwa [List.getElem_append_left hi] at hb
    · intro i hi
      have hb := h (p.length + i) (by simpa using hi)
      rw [List.getElem_append_right (by omega)] at hb
      simpa [Nat.add_assoc] using hb
  · rintro ⟨hp, hq⟩ i hi
    by_cases h : i < p.length
    · simpa [List.getElem_append_left h] using hp i h
    · rw [List.getElem_append_right (by omega)]
      have := hq (i - p.length) (by simp at hi; omega)
      omega

public theorem invSeq_split_prefix {P : ℕ → Prop} {l : List ℕ}
    (h : l.Pairwise fun x y => ¬ P x → ¬ P y) :
    ∃ p q, l = p ++ q ∧ (∀ x ∈ p, P x) ∧ ∀ y ∈ q, ¬ P y := by
  induction l with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.pairwise_cons.mp h
    by_cases hp : P x
    · obtain ⟨p, q, rfl, hp', hq⟩ := ih hl
      exact ⟨x :: p, q, rfl, by simpa using And.intro hp hp', hq⟩
    · exact ⟨[], x :: l, rfl, by simp, by simpa using And.intro hp (fun y hy => hx y hy hp)⟩

public def invSeqWordEquivOfFlip (R : Bool → ℕ → ℕ → ℕ → Prop) (B : List ℕ → Prop)
    (f : List ℕ → List ℕ) (hf : ∀ {b : Bool} {l : List ℕ}, l.Triplewise (R b) → B l →
      (f l).Perm l ∧ (f l).Triplewise (R !b) ∧ B (f l) ∧ f (f l) = l) (n : ℕ) :
    let W (b : Bool) := {l : List ℕ // l.Triplewise (R b) ∧ B l ∧ l.length = n}
    W false ≃ W true := by
  intro W
  let go {b : Bool} (w : W b) : W (!b) :=
    let h := hf w.2.1 w.2.2.1
    ⟨f w.1, h.2.1, h.2.2.1, h.1.length_eq.trans w.2.2.2⟩
  exact {
    toFun := go
    invFun := go
    left_inv w := Subtype.ext (hf w.2.1 w.2.2.1).2.2.2
    right_inv w := Subtype.ext (hf w.2.1 w.2.2.1).2.2.2 }

namespace invSeq_wilf_000_010_100_120_101_110

/-- The first three conditions exclude `000` and `010`, `100`, and `120`, respectively.
The final condition excludes `110` when the second copy is at the end, and `101` otherwise. -/
private def Allowed (atEnd : Bool) (x y z : ℕ) : Prop :=
  (x = z → y < x) ∧ (y = z → x ≤ y) ∧ (x < y → x ≤ z) ∧
    if atEnd then x = y → x ≤ z else x = z → x ≤ y

@[expose] public def IsInversion (l : List ℕ) : Prop :=
  ∀ i (hi : i < l.length), l[i] ≤ i

/-- The entries after the first occurrence of the block maximum. -/
private def afterMax (atEnd : Bool) (a : ℕ) (t : List ℕ) (dup : Bool) : List ℕ :=
  if dup then (if atEnd then t ++ [a] else a :: t) else t

private theorem afterMax_perm (atEnd dup : Bool) (a : ℕ) (t : List ℕ) :
    (afterMax (!atEnd) a t dup).Perm (afterMax atEnd a t dup) := by
  cases dup <;> cases atEnd <;>
    simp [afterMax, List.perm_append_singleton, (List.perm_append_singleton a t).symm]

private theorem Allowed.of_prefix {atEnd : Bool} {x y z : ℕ}
    (hy : x < y) (hz : x < z) : Allowed atEnd x y z := by
  cases atEnd <;> simp only [Allowed, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem Allowed.of_suffix {atEnd : Bool} {x y z : ℕ}
    (hx : x < z) (hy : y < z) : Allowed atEnd x y z := by
  cases atEnd <;> simp only [Allowed, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem Allowed.same_ends {atEnd : Bool} {a y : ℕ} (h : Allowed atEnd a y a) :
    atEnd = true ∧ y < a := by
  cases atEnd <;> simp [Allowed] at h ⊢ <;> omega

private theorem Allowed.same_start {atEnd : Bool} {a y : ℕ} (h : Allowed atEnd a a y)
    (hy : y ≤ a) : atEnd = false ∧ y < a := by
  cases atEnd <;> simp [Allowed] at h ⊢ <;> omega

/-- A word with distinct entries whose triples all satisfy `Allowed atEnd` has all its triples
in `Allowed atEnd'` too: the two conditions differ only when the first entry is repeated. -/
private theorem triplewise_of_nodup {atEnd atEnd' : Bool} {l : List ℕ} (hn : l.Nodup)
    (h : l.Triplewise (Allowed atEnd)) : l.Triplewise (Allowed atEnd') := by
  induction h with
  | nil => exact .nil
  | @cons x l hx _ ih =>
    obtain ⟨hxl, hl⟩ := List.nodup_cons.mp hn
    refine .cons (hx.imp_of_mem fun {y z} hy hz hh => ?_) (ih hl)
    have hxy : x ≠ y := fun he => hxl (he ▸ hy)
    have hxz : x ≠ z := fun he => hxl (he ▸ hz)
    cases atEnd' <;> simpa [Allowed, hxy, hxz] using And.intro hh.2.1 hh.2.2.1

/-- If every entry of `t` is below `a` and the block formed by `a`, `t` and possibly a second
`a` satisfies `Allowed atEnd`, then moving the second `a` to the other side of `t` gives a
block satisfying the other condition. -/
private theorem block_triplewise {atEnd dup : Bool} {a : ℕ} {t : List ℕ} (ht : ∀ x ∈ t, x < a)
    (h : (a :: afterMax atEnd a t dup).Triplewise (Allowed atEnd)) :
    (a :: afterMax (!atEnd) a t dup).Triplewise (Allowed !atEnd) := by
  have hat : (a :: t).Triplewise (Allowed atEnd) := by
    cases dup
    · exact h
    cases atEnd
    · exact (List.triplewise_cons.mp h).2
    · exact (List.triplewise_append (l₁ := a :: t).mp h).1
  -- Avoidance of `100` makes the entries of `t` distinct.
  have hn : (a :: t).Nodup := List.nodup_cons.mpr ⟨fun hx => (ht a hx).false,
    (List.triplewise_cons.mp hat).1.imp_of_mem fun hx _ hh he => (ht _ hx).not_ge (hh.2.1 he)⟩
  have hat' := triplewise_of_nodup (atEnd' := !atEnd) hn hat
  cases dup
  · exact hat'
  cases atEnd
  · refine List.triplewise_append (l₁ := a :: t).mpr ⟨hat', by simp, by simp, ?_⟩
    simp only [List.mem_singleton, forall_eq]
    refine List.pairwise_cons.mpr ⟨fun y hy => ?_, List.pairwise_of_forall_mem_list ?_⟩
    · simp [Allowed, ht y hy, (ht y hy).ne, (ht y hy).not_gt]
    · intro x hx y hy
      simp [Allowed, (ht x hx).ne, (ht y hy).ne, (ht x hx).le]
  · refine .cons (List.pairwise_cons.mpr ⟨fun x hx => ?_, (List.triplewise_cons.mp hat').1⟩) hat'
    simp [Allowed, (ht x hx).ne']

private theorem split_after_max {atEnd : Bool} {a : ℕ} {r : List ℕ}
    (h : r.Pairwise (Allowed atEnd a)) (hle : ∀ x ∈ r, x ≤ a) :
    ∃ t dup, r = afterMax atEnd a t dup ∧ ∀ x ∈ t, x < a := by
  by_cases ha : a ∈ r
  · obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp ha
    obtain ⟨_, hr, hcross⟩ := List.pairwise_append.mp h
    have hleft : ∀ x ∈ u, atEnd = true ∧ x < a :=
      fun x hx => (hcross x hx a (by simp)).same_ends
    have hright : ∀ x ∈ v, atEnd = false ∧ x < a := fun x hx =>
      ((List.pairwise_cons.mp hr).1 x hx).same_start (hle x (by simp [hx]))
    cases atEnd
    · have hu : u = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx =>
        Bool.noConfusion (hleft x hx).1
      subst u
      exact ⟨v, true, rfl, fun x hx => (hright x hx).2⟩
    · have hv : v = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx =>
        Bool.noConfusion (hright x hx).1
      subst v
      exact ⟨u, true, rfl, fun x hx => (hleft x hx).2⟩
  · refine ⟨r, false, rfl, fun x hx => lt_of_le_of_ne (hle _ hx) ?_⟩
    rintro rfl
    exact ha hx

/-- Cut the word before the first entry above its first entry `a`. In the block before the cut,
move a second copy of `a`, if there is one, to the other side of the smaller entries. Then
process the rest. `InversionSequenceWilf101110` makes the same cut but reverses the rest of the
block instead. -/
private def flip : List ℕ → List ℕ
  | [] => []
  | a :: r =>
    let s := r.takeWhile (· ≤ a)
    a :: afterMax (s.head? == some a) a (s.erase a) (decide (a ∈ s)) ++
      flip (r.dropWhile (· ≤ a))
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_dropWhile_le _ _)

/-- On a block whose entries in `t` are below its first entry `a`, followed by a word `w` with
no entry at most `a`, `flip` moves the second copy of `a`, if any, and continues with `w`. -/
private theorem flip_block {atEnd dup : Bool} {a : ℕ} {t w : List ℕ} (ht : ∀ x ∈ t, x < a)
    (hw : ∀ y ∈ w, ¬ y ≤ a) :
    flip (a :: afterMax atEnd a t dup ++ w) = a :: afterMax (!atEnd) a t dup ++ flip w := by
  have ha : a ∉ t := fun h => (ht a h).false
  have hs : ∀ x ∈ afterMax atEnd a t dup, decide (x ≤ a) = true := by
    have := fun x hx => (ht x hx).le
    cases dup <;> cases atEnd <;> simpa [afterMax, or_imp, forall_and] using this
  have hcut : w.takeWhile (· ≤ a) = [] ∧ w.dropWhile (· ≤ a) = w := by
    cases w with
    | nil => simp
    | cons y w => simp [hw y (by simp)]
  rw [List.cons_append, flip, List.takeWhile_append_of_pos hs, List.dropWhile_append_of_pos hs,
    hcut.1, hcut.2, List.append_nil]
  congr 2
  cases dup
  · simp [afterMax, ha]
  cases atEnd
  · simp [afterMax]
  cases t with
  | nil => simp [afterMax]
  | cons x t =>
    have hat : a ∉ t := fun h => ha (List.mem_cons_of_mem _ h)
    simp [afterMax, List.erase_append_right _ hat, (ht x (by simp)).ne]

/-- If all triples of `l` satisfy `Allowed atEnd` and every `l[i]` is at most `m + i`, then
`flip l` rearranges `l`, satisfies the other condition and the same bounds, and flips back. -/
private theorem flip_spec {atEnd : Bool} {m : ℕ} {l : List ℕ}
    (h : l.Triplewise (Allowed atEnd)) (hb : ∀ i (hi : i < l.length), l[i] ≤ m + i) :
    (flip l).Perm l ∧ (flip l).Triplewise (Allowed !atEnd) ∧
      (∀ i (hi : i < (flip l).length), (flip l)[i] ≤ m + i) ∧ flip (flip l) = l := by
  cases l with
  | nil => simp [flip]
  | cons a r =>
    have hr := (List.triplewise_cons.mp h).1
    -- After an entry above `a`, avoidance of `010` and `120` keeps every entry above `a`.
    obtain ⟨s, w, rfl, hs, hw⟩ := invSeq_split_prefix (P := (· ≤ a))
      (hr.imp fun {x y} hh hx hy => by have := hh.1; have := hh.2.2.1; omega)
    obtain ⟨t, dup, rfl, ht⟩ := split_after_max (List.pairwise_append.mp hr).1 hs
    have ha : a ≤ m := by simpa using hb 0 (by simp)
    rw [← List.cons_append] at h hb ⊢
    obtain ⟨hblock, hwt, -⟩ := List.triplewise_append.mp h
    obtain ⟨hperm, htrip, hbound, hinv⟩ := flip_spec hwt (invSeqBounded_append.mp hb).2
    have hw' : ∀ y ∈ flip w, ¬ y ≤ a := fun y hy => hw y (hperm.mem_iff.mp hy)
    have hp := (afterMax_perm atEnd dup a t).cons a
    have hle : ∀ x ∈ a :: afterMax (!atEnd) a t dup, x ≤ a := fun x hx =>
      List.forall_mem_cons (p := (· ≤ a)).mpr ⟨le_rfl, hs⟩ x (hp.mem_iff.mp hx)
    have hlt : ∀ x ∈ a :: afterMax (!atEnd) a t dup, ∀ y ∈ flip w, x < y := fun x hx y hy =>
      (hle x hx).trans_lt (lt_of_not_ge (hw' y hy))
    rw [flip_block ht hw, flip_block ht hw', hinv, Bool.not_not]
    refine ⟨hp.append hperm, List.triplewise_append.mpr ⟨block_triplewise ht hblock, htrip,
      fun x hx => List.pairwise_of_forall_mem_list fun y hy z hz =>
        .of_prefix (hlt x hx y hy) (hlt x hx z hz),
      fun z hz => List.pairwise_of_forall_mem_list fun x hx y hy =>
        .of_suffix (hlt x hx z hz) (hlt y hy z hz)⟩,
      invSeqBounded_append.mpr ⟨fun i hi => ?_, by rwa [hp.length_eq]⟩, rfl⟩
    exact (hle _ (List.getElem_mem hi)).trans (by omega)
termination_by l.length
decreasing_by subst_vars; simp

private def patterns (atEnd : Bool) : Set (Fin 3 → ℕ) :=
  if atEnd then {![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 1, 0], ![1, 2, 0]}
  else {![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 2, 0]}

private theorem allowed_iff (atEnd : Bool) (x y z : ℕ) :
    Allowed atEnd x y z ↔ ∀ p ∈ patterns atEnd, ¬ InvSeqPatternSameOrder x y z p := by
  have h000 : InvSeqPatternSameOrder x y z ![0, 0, 0] ↔ x = y ∧ y = z := by
    simp [invSeqPatternSameOrder_iff]
    omega
  have h010 : InvSeqPatternSameOrder x y z ![0, 1, 0] ↔ x = z ∧ x < y := by
    simp [invSeqPatternSameOrder_iff]
    omega
  have h100 : InvSeqPatternSameOrder x y z ![1, 0, 0] ↔ y = z ∧ y < x := by
    simp [invSeqPatternSameOrder_iff]
    omega
  have h101 : InvSeqPatternSameOrder x y z ![1, 0, 1] ↔ x = z ∧ y < x := by
    simp [invSeqPatternSameOrder_iff]
    omega
  have h110 : InvSeqPatternSameOrder x y z ![1, 1, 0] ↔ x = y ∧ z < x := by
    simp [invSeqPatternSameOrder_iff]
    omega
  have h120 : InvSeqPatternSameOrder x y z ![1, 2, 0] ↔ x < y ∧ z < x := by
    simp [invSeqPatternSameOrder_iff]
    omega
  cases atEnd <;> simp [Allowed, patterns, h000, h010, h100, h101, h110, h120] <;> omega

private theorem allowed_ofFn_iff {n : ℕ} (atEnd : Bool) (e : Fin n → ℕ) :
    (List.ofFn e).Triplewise (Allowed atEnd) ∧ IsInversion (List.ofFn e) ↔
      (∀ i, e i ≤ i) ∧ ∀ p ∈ patterns atEnd, ¬ InvSeqContainsPattern e p := by
  have hbound : IsInversion (List.ofFn e) ↔ ∀ i, e i ≤ i := by
    simp [IsInversion, Fin.forall_iff]
  rw [hbound, triplewise_ofFn_iff_forall_not_invSeqContainsPattern (allowed_iff atEnd),
    and_comm]

private noncomputable def listEquiv (atEnd : Bool) (n : ℕ) :
    {e : Fin n → ℕ // (∀ i, e i ≤ i) ∧ ∀ p ∈ patterns atEnd, ¬ InvSeqContainsPattern e p} ≃
      {l : List ℕ // l.Triplewise (Allowed atEnd) ∧ IsInversion l ∧ l.length = n} :=
  Equiv.ofBijective (fun e => ⟨List.ofFn e.1, and_assoc.mp
    ⟨(allowed_ofFn_iff _ _).mpr e.2, List.length_ofFn⟩⟩)
    ⟨fun e e' h => Subtype.ext (List.ofFn_injective (congrArg Subtype.val h)),
      fun ⟨l, ht, hb, hn⟩ => by
        subst n
        refine ⟨⟨l.get, (allowed_ofFn_iff _ _).mp ?_⟩, Subtype.ext (List.ofFn_get l)⟩
        simpa using And.intro ht hb⟩

private theorem count_eq (n : ℕ) :
    invSeqAvoidCount (patterns false) n = invSeqAvoidCount (patterns true) n := by
  let e := invSeqWordEquivOfFlip Allowed IsInversion flip (fun ht hb => by
    simpa [IsInversion] using flip_spec (m := 0) ht (by simpa [IsInversion] using hb)) n
  exact Nat.card_congr ((listEquiv false n).trans (e.trans (listEquiv true n).symm))

end invSeq_wilf_000_010_100_120_101_110

/-- **I-Wilf equivalence of $\{000, 010, 100, 101, 120\}$ and $\{000, 010, 100, 110, 120\}$.**
Write length-3 patterns as digit strings ($101$ is the pattern $(1, 0, 1)$) and let $|I_n(B)|$ be
the number of inversion sequences of length $n$ that avoid every pattern in the set $B$. Then for
every $n \ge 0$, $|I_n(\{000, 010, 100, 101, 120\})| = |I_n(\{000, 010, 100, 110, 120\})|$.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Theorem 4 (`integers-2024-A76-thm-4`). -/
public theorem invSeq_wilf_000_010_100_120_101_110 :
    invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 2, 0]}
        : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 1, 0], ![1, 2, 0]}
          : Set (Fin 3 → ℕ)) := by
  funext n
  exact invSeq_wilf_000_010_100_120_101_110.count_eq n

end MetaMathlibExt
