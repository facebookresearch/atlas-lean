/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.InfiniteLittlestoneTrees
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators

/-!
# The Littlestone dimension of a union and of a finite class

For classes `H₁` and `H₂` of binary concepts, the Littlestone dimension of the union is at most
the sum of the two dimensions plus one (`littlestoneDimension_union_le`). A finite class `H` has
Littlestone dimension at most `Nat.log 2 H.ncard` (`littlestoneDimension_le_log_ncard`).

Both bounds come from trees. A Littlestone tree of depth `m + 1` splits at its root point `r`
into two trees of depth `m`, one for the concepts labelling `r` with each label; conversely two
such trees join into one. For the union, the class `H₂` is kept whole while `H₁` is split, by
induction on the depth that `H₁` may reach. For a finite class, the `2 ^ m` label sequences of a
tree of depth `m` are realized by distinct concepts.
-/

@[expose] public section

namespace Cslib.MachineLearning.Littlestone

open Cslib.MachineLearning.PACLearning

variable {X : Type*}

-- A tree shattered by a class is shattered by every larger class.
private theorem isLittlestoneTree_mono {H H' : ConceptClass X Bool} (hHH' : H ⊆ H') {d : ℕ∞}
    {x : {u : List Bool // (u.length : ℕ∞) < d} → X} (hx : IsLittlestoneTree H d x) :
    IsLittlestoneTree H' d x := fun y hy => by
  obtain ⟨h, hh, hval⟩ := hx y hy
  exact ⟨h, hHH' hh, hval⟩

-- A class with a tree has one for every larger class.
private theorem hasLittlestoneTree_mono {H H' : ConceptClass X Bool} (hHH' : H ⊆ H') {d : ℕ∞}
    (h : HasLittlestoneTree H d) : HasLittlestoneTree H' d :=
  let ⟨x, hx⟩ := h
  ⟨x, isLittlestoneTree_mono hHH' hx⟩

-- A tree of depth `n` gives trees of every smaller depth.
private theorem hasLittlestoneTree_of_le {H : ConceptClass X Bool} {m n : ℕ} (hmn : m ≤ n)
    (h : HasLittlestoneTree H n) : HasLittlestoneTree H m := by
  obtain ⟨x, hx⟩ := h
  have hmn' : (m : ℕ∞) ≤ n := by exact_mod_cast hmn
  refine ⟨fun u => x ⟨u.1, lt_of_lt_of_le u.2 hmn'⟩, fun y hy => ?_⟩
  obtain ⟨h, hh, hval⟩ := hx y (le_trans hy hmn')
  exact ⟨h, hh, fun i => hval i⟩

-- A tree of depth zero exists exactly for a nonempty class.
private theorem hasLittlestoneTree_zero_iff {H : ConceptClass X Bool} :
    HasLittlestoneTree H ((0 : ℕ) : ℕ∞) ↔ H.Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨h, hh, -⟩ := hx [] (by simp)
    exact ⟨h, hh⟩
  · rintro ⟨h, hh⟩
    refine ⟨fun u => absurd u.2 (by simp), fun y hy => ⟨h, hh, fun i => ?_⟩⟩
    have : y.length = 0 := by exact_mod_cast nonpos_iff_eq_zero.mp (by simpa using hy)
    exact absurd i.isLt (by omega)

private theorem cons_length_lt {n : ℕ} (c : Bool) {u : List Bool} (hu : (u.length : ℕ∞) < n) :
    ((c :: u).length : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) := by
  have : u.length < n := by exact_mod_cast hu
  simp only [List.length_cons]
  exact_mod_cast Nat.succ_lt_succ this

-- The subtree below the root on the side of the label `c` is shattered by the concepts that give
-- the root that label.
private theorem isLittlestoneTree_restrict {H : ConceptClass X Bool} {n : ℕ}
    {x : {u : List Bool // (u.length : ℕ∞) < ((n + 1 : ℕ) : ℕ∞)} → X}
    (hx : IsLittlestoneTree H ((n + 1 : ℕ) : ℕ∞) x) (c : Bool) :
    IsLittlestoneTree {h ∈ H | h (x ⟨[], by simp⟩) = c} n
      (fun u => x ⟨c :: u.1, cons_length_lt c u.2⟩) := by
  intro y hy
  have hy' : ((c :: y).length : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) := by
    have : y.length ≤ n := by exact_mod_cast hy
    simp only [List.length_cons]
    exact_mod_cast Nat.succ_le_succ this
  obtain ⟨h, hh, hval⟩ := hx (c :: y) hy'
  refine ⟨h, ⟨hh, ?_⟩, fun i => ?_⟩
  · exact hval ⟨0, by simp⟩
  · exact hval ⟨i.val + 1, by simp⟩

-- Two trees of depth `n`, for the concepts giving the point `r` each label, join into a tree of
-- depth `n + 1` with root `r`.
private theorem hasLittlestoneTree_succ_of_split {H : ConceptClass X Bool} {n : ℕ} (r : X)
    (h₀ : HasLittlestoneTree {h ∈ H | h r = false} n)
    (h₁ : HasLittlestoneTree {h ∈ H | h r = true} n) :
    HasLittlestoneTree H ((n + 1 : ℕ) : ℕ∞) := by
  obtain ⟨x₀, hx₀⟩ := h₀
  obtain ⟨x₁, hx₁⟩ := h₁
  have hlen : ∀ u : {u : List Bool // (u.length : ℕ∞) < ((n + 1 : ℕ) : ℕ∞)}, u.1 ≠ [] →
      ((u.1.tail).length : ℕ∞) < n := fun u hu => by
    have : u.1.length < n + 1 := by exact_mod_cast u.2
    have : 0 < u.1.length := List.length_pos_iff.mpr hu
    have : u.1.tail.length < n := by rw [List.length_tail]; omega
    exact_mod_cast this
  have hcons : ∀ {c : Bool} {v : List Bool}, ((c :: v).length : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) →
      (v.length : ℕ∞) < n := fun {c v} p => by
    have : v.length + 1 < n + 1 := by exact_mod_cast p
    exact_mod_cast Nat.lt_of_succ_lt_succ this
  let x : {u : List Bool // (u.length : ℕ∞) < ((n + 1 : ℕ) : ℕ∞)} → X := fun u =>
    if hu : u.1 = [] then r else
      cond (u.1.head hu) (x₁ ⟨u.1.tail, hlen u hu⟩) (x₀ ⟨u.1.tail, hlen u hu⟩)
  refine ⟨x, fun y hy => ?_⟩
  cases y with
  | nil =>
    obtain ⟨h, hh, -⟩ := hx₀ [] (by simp)
    exact ⟨h, hh.1, fun i => absurd i.isLt (by simp)⟩
  | cons c w =>
    have hw : (w.length : ℕ∞) ≤ n := by
      have : w.length + 1 ≤ n + 1 := by exact_mod_cast hy
      exact_mod_cast Nat.le_of_succ_le_succ this
    have hroot : ∀ p, x ⟨[], p⟩ = r := fun p => dite_eq_left_of_eq_true (eq_self _)
    have hstep : ∀ (v : List Bool) p,
        x ⟨c :: v, p⟩ = cond c (x₁ ⟨v, hcons p⟩) (x₀ ⟨v, hcons p⟩) := fun v p => by
      simp only [x, List.cons_ne_nil, dite_false, List.head_cons, List.tail_cons]
    cases c with
    | false =>
      obtain ⟨h, ⟨hh, hr⟩, hval⟩ := hx₀ w hw
      refine ⟨h, hh, fun i => ?_⟩
      rcases i with ⟨_ | j, hj⟩
      · simpa [hroot] using hr
      · have := hval ⟨j, by simpa using hj⟩
        simpa [hstep] using this
    | true =>
      obtain ⟨h, ⟨hh, hr⟩, hval⟩ := hx₁ w hw
      refine ⟨h, hh, fun i => ?_⟩
      rcases i with ⟨_ | j, hj⟩
      · simpa [hroot] using hr
      · have := hval ⟨j, by simpa using hj⟩
        simpa [hstep] using this

-- A tree of depth `m + 1` for `H₁ ∪ H₂` gives, below its root, trees of depth `m` for the
-- concepts of `H₁` giving the root each label, together with all of `H₂`.
private theorem exists_split_union {H₁ H₂ : ConceptClass X Bool} {m : ℕ}
    (h : HasLittlestoneTree (H₁ ∪ H₂) ((m + 1 : ℕ) : ℕ∞)) :
    ∃ r : X, ∀ c : Bool, HasLittlestoneTree ({h ∈ H₁ | h r = c} ∪ H₂) m := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x ⟨[], by simp⟩, fun c =>
    ⟨_, isLittlestoneTree_mono ?_ (isLittlestoneTree_restrict hx c)⟩⟩
  rintro g ⟨hg | hg, hc⟩
  · exact Or.inl ⟨hg, hc⟩
  · exact Or.inr hg

-- The induction: a tree of depth `a + b + 2` for `H₁ ∪ H₂` forces a tree of depth `a + 1` for
-- `H₁` or of depth `b + 1` for `H₂`.
private theorem hasLittlestoneTree_of_union {H₂ : ConceptClass X Bool} (b : ℕ) :
    ∀ (a : ℕ) (H₁ : ConceptClass X Bool),
      HasLittlestoneTree (H₁ ∪ H₂) ((a + b + 2 : ℕ) : ℕ∞) →
        HasLittlestoneTree H₁ ((a + 1 : ℕ) : ℕ∞) ∨ HasLittlestoneTree H₂ ((b + 1 : ℕ) : ℕ∞) := by
  intro a
  induction a with
  | zero =>
    intro H₁ h
    obtain ⟨r, hr⟩ := exists_split_union (m := b + 1)
      (by rwa [show 0 + b + 2 = b + 1 + 1 by omega] at h)
    by_cases hboth : HasLittlestoneTree {h ∈ H₁ | h r = false} ((0 : ℕ) : ℕ∞) ∧
        HasLittlestoneTree {h ∈ H₁ | h r = true} ((0 : ℕ) : ℕ∞)
    · exact Or.inl (hasLittlestoneTree_succ_of_split r hboth.1 hboth.2)
    · right
      obtain ⟨c, hc⟩ : ∃ c : Bool, ¬HasLittlestoneTree {h ∈ H₁ | h r = c} ((0 : ℕ) : ℕ∞) := by
        by_contra hall
        push Not at hall
        exact hboth ⟨hall false, hall true⟩
      rw [hasLittlestoneTree_zero_iff, Set.not_nonempty_iff_eq_empty] at hc
      simpa [hc] using hr c
  | succ a ih =>
    intro H₁ h
    obtain ⟨r, hr⟩ := exists_split_union (m := a + b + 2)
      (by rwa [show a + 1 + b + 2 = a + b + 2 + 1 by omega] at h)
    by_cases hboth : HasLittlestoneTree {h ∈ H₁ | h r = false} ((a + 1 : ℕ) : ℕ∞) ∧
        HasLittlestoneTree {h ∈ H₁ | h r = true} ((a + 1 : ℕ) : ℕ∞)
    · exact Or.inl (hasLittlestoneTree_succ_of_split r hboth.1 hboth.2)
    · obtain ⟨c, hc⟩ : ∃ c : Bool,
          ¬HasLittlestoneTree {h ∈ H₁ | h r = c} ((a + 1 : ℕ) : ℕ∞) := by
        by_contra hall
        push Not at hall
        exact hboth ⟨hall false, hall true⟩
      exact Or.inr ((ih _ (hr c)).resolve_left hc)

private theorem le_littlestoneDimension {H : ConceptClass X Bool} {n : ℕ}
    (h : HasLittlestoneTree H n) : (n : ℕ∞) ≤ littlestoneDimension H :=
  le_sSup ⟨n, rfl, h⟩

private theorem littlestoneDimension_le_iff {H : ConceptClass X Bool} {n : ℕ} :
    littlestoneDimension H ≤ n ↔ ¬HasLittlestoneTree H ((n + 1 : ℕ) : ℕ∞) := by
  constructor
  · intro hle htree
    have := (le_littlestoneDimension htree).trans hle
    norm_cast at this
    omega
  · intro hno
    refine sSup_le ?_
    rintro d ⟨m, rfl, hm⟩
    by_contra hlt
    have : n + 1 ≤ m := by
      have : n < m := by exact_mod_cast not_le.mp hlt
      omega
    exact hno (hasLittlestoneTree_of_le this hm)

/-- **The Littlestone dimension of a union.** Let $H_1$ and $H_2$ be classes of concepts
$h : X \to \{\mathrm{false}, \mathrm{true}\}$, and let $\mathrm{Ldim}(H)$ be the Littlestone
dimension of a class $H$ in $\mathbb{N} \cup \{\infty\}$: the supremum of the depths $d \in
\mathbb{N}$ of complete binary trees whose nodes are labelled by points of $X$ and whose every
root-to-leaf path is realized by a concept of $H$, that is, a concept giving the point of each node
of the path the label of the branch the path takes there; the supremum of the empty set is $0$.
Then
$$\mathrm{Ldim}(H_1 \cup H_2) \le \mathrm{Ldim}(H_1) + \mathrm{Ldim}(H_2) + 1.$$

Source: derived here. -/
theorem littlestoneDimension_union_le (H₁ H₂ : ConceptClass X Bool) :
    littlestoneDimension (H₁ ∪ H₂) ≤ littlestoneDimension H₁ + littlestoneDimension H₂ + 1 := by
  by_cases h₁ : littlestoneDimension H₁ = ⊤
  · simp [h₁]
  by_cases h₂ : littlestoneDimension H₂ = ⊤
  · simp [h₂]
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp h₁
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp h₂
  rw [← ha, ← hb, show (a : ℕ∞) + b + 1 = ((a + b + 1 : ℕ) : ℕ∞) by push_cast; ring,
    littlestoneDimension_le_iff]
  intro htree
  rcases hasLittlestoneTree_of_union b a H₁
      (by simpa [show a + b + 1 + 1 = a + b + 2 by omega] using htree) with h | h
  · have := (le_littlestoneDimension h).trans_eq ha.symm
    norm_cast at this
    omega
  · have := (le_littlestoneDimension h).trans_eq hb.symm
    norm_cast at this
    omega

-- Two lists of the same length that differ agree up to a first index where they differ.
private theorem exists_take_eq_getElem_ne : ∀ (y z : List Bool), y.length = z.length → y ≠ z →
    ∃ (i : ℕ) (hy : i < y.length) (hz : i < z.length), y.take i = z.take i ∧ y[i] ≠ z[i]
  | [], [], _, h => absurd rfl h
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: y, b :: z, hl, hne => by
    by_cases hab : a = b
    · subst hab
      have hyz : y ≠ z := fun h => hne (h ▸ rfl)
      obtain ⟨i, hi, hz, ht, hg⟩ :=
        exists_take_eq_getElem_ne y z (by simpa using hl) hyz
      exact ⟨i + 1, by simpa using hi, by simpa using hz, by simp [ht], by simpa using hg⟩
    · exact ⟨0, by simp, by simp, by simp, by simpa using hab⟩

-- A tree of depth `n` for a finite class needs `2 ^ n` distinct concepts.
private theorem two_pow_le_ncard {H : ConceptClass X Bool} (hH : H.Finite) {n : ℕ}
    (h : HasLittlestoneTree H n) : 2 ^ n ≤ H.ncard := by
  obtain ⟨x, hx⟩ := h
  choose g hgH hgv using fun v : List.Vector Bool n => hx v.1 (by simp [v.2])
  have hinj : Function.Injective (fun v : List.Vector Bool n => (⟨g v, hgH v⟩ : H)) := by
    intro v w hvw
    have hgw : g v = g w := congrArg Subtype.val hvw
    by_contra hne
    have hne' : v.1 ≠ w.1 := fun h => hne (Subtype.ext h)
    obtain ⟨i, hi, hiw, htake, hget⟩ :=
      exists_take_eq_getElem_ne v.1 w.1 (by simp [v.2, w.2]) hne'
    have h₁ := hgv v ⟨i, hi⟩
    have h₂ := hgv w ⟨i, hiw⟩
    rw [hgw] at h₁
    have hnode : ∀ p q, x ⟨v.1.take i, p⟩ = x ⟨w.1.take i, q⟩ := fun p q =>
      congrArg x (Subtype.ext htake)
    exact hget (h₁.symm.trans ((congrArg (g w) (hnode _ _)).trans h₂))
  have := hH.to_subtype
  have hcard := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_eq_fintype_card, card_vector, Fintype.card_bool, Nat.card_coe_set_eq] at hcard

/-- **The Littlestone dimension of a finite class.** Let $H$ be a finite class of concepts
$h : X \to \{\mathrm{false}, \mathrm{true}\}$ with $|H|$ elements, and let $\mathrm{Ldim}(H)$ be its
Littlestone dimension: the supremum, in $\mathbb{N} \cup \{\infty\}$, of the depths $d \in
\mathbb{N}$ of complete binary trees whose nodes are labelled by points of $X$ and whose every
root-to-leaf path is realized by a concept of $H$, that is, a concept giving the point of each node
of the path the label of the branch the path takes there; the supremum of the empty set is $0$.
Then $\mathrm{Ldim}(H) \le \lfloor \log_2 |H| \rfloor$, where $\lfloor \log_2 0 \rfloor = 0$. For a
nonempty class this says $2^{\mathrm{Ldim}(H)} \le |H|$.

Source: derived here. -/
theorem littlestoneDimension_le_log_ncard {H : ConceptClass X Bool} (hH : H.Finite) :
    littlestoneDimension H ≤ Nat.log 2 H.ncard := by
  refine sSup_le ?_
  rintro d ⟨n, rfl, hn⟩
  exact_mod_cast Nat.le_log_of_pow_le one_lt_two (two_pow_le_ncard hH hn)

end Cslib.MachineLearning.Littlestone
