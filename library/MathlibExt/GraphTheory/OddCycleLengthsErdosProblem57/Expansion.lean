/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Expander
public import MathlibExt.GraphTheory.OddCycleLengthsErdosProblem57.Routes
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Linarith

/-!
# Accessible triples in expanding sets

A finite set of vertices expands resiliently if after the deletion of any set of at most a given
number of its vertices the rest contains more than half of them in a set whose subsets of at most
half as many vertices have a large boundary (`BoundaryExpands`), and which has a nonempty subset in
which every vertex has at least two neighbours and at every vertex of which it expands strongly
(`ExpandsStronglyAt`); see `ResilientlyExpanding`. A finite set with fewer than `2 ^ m` and more
than `2 * deletionBudget m n` vertices that expands resiliently with factor `n > 0` under the
deletion of `deletionBudget m n` vertices contains an accessible triple
(`ResilientlyExpanding.accessibleTriple`).

Here `|s|` stands for `s.ncard`, which is 0 for an infinite set.
-/

@[expose] public section

open Finset SimpleGraph SimpleGraph.Walk

namespace MathlibExt.GraphTheory.OddCycleLengths

variable {V : Type*} {G : SimpleGraph V} {i j L m n D N M : ℕ} {s t u : Set V}
  {a b x y z : V} {A B C R W : Set V}

/-! ### Reaching more than half of a finite set -/

/-- A path of length at most $L$ inside $s$ is one inside every larger set. -/
private lemma ShortPath.mono (h : ShortPath G s L a b) (hst : s ⊆ t) : ShortPath G t L a b := by
  obtain ⟨p, hp, hl, hs⟩ := h
  exact ⟨p, hp, hl, fun z hz ↦ hst (hs z hz)⟩

/-- Paths of length at most $i$ from $x$ to $y$ and at most $j$ from $y$ to $z$ inside $s$ give a
path of length at most $i + j$ from $x$ to $z$ inside $s$. -/
private lemma ShortPath.trans (h : ShortPath G s i x y) (h' : ShortPath G s j y z) :
    ShortPath G s (i + j) x z := by
  classical
  obtain ⟨p, hp, lp, sp⟩ := h
  obtain ⟨q, hq, lq, sq⟩ := h'
  refine ⟨(p.append q).bypass, bypass_isPath _, (length_bypass_le_length _).trans ?_, ?_⟩
  · rw [length_append]; omega
  intro w hw
  exact ((mem_support_append_iff ..).mp ((p.append q).support_bypass_subset_support hw)).elim
    (sp w) (sq w)

/-- A path of length at most $i$ has length at most $j$ for every $j \ge i$. -/
private lemma ShortPath.of_le (h : ShortPath G s i x y) (hi : i ≤ j) : ShortPath G s j x y := by
  obtain ⟨p, hp, lp, sp⟩ := h
  exact ⟨p, hp, lp.trans hi, sp⟩

/-- More than $N/2$ vertices of $s$ can be joined to a vertex of $A$ by a path of length at most $d$
with all vertices in $s$. -/
private def ReachesMajority (G : SimpleGraph V) (s A : Set V) (N d : ℕ) : Prop :=
  ∃ P ⊆ s, N < 2 * P.ncard ∧ ∀ p ∈ P, ∃ a ∈ A, ShortPath G s d a p

/-- The vertex $x$ reaches more than $N/2$ vertices of $R \setminus W$ by paths of length at most
$d$ inside $R \setminus W$. As a predicate of $W$ and $x$ this takes the place of `live` in
`HasStableCores` and `Accessible`. -/
private def ReachesMajorityAvoiding (G : SimpleGraph V) (R : Set V) (N d : ℕ) (W : Set V)
    (x : V) : Prop :=
  ReachesMajority G (R \ W) {x} N d

/-- Two subsets of a finite set that both have more than half of its elements have a common element.
-/
private lemma exists_mem_of_majorities (hs : s.Finite) (hA : A ⊆ s) (hB : B ⊆ s)
    (ha : s.ncard < 2 * A.ncard) (hb : s.ncard < 2 * B.ncard) : ∃ x ∈ A, x ∈ B := by
  by_contra! h
  have hd := Set.disjoint_left.mpr h
  have hh := Set.ncard_le_ncard (Set.union_subset hA hB) hs
  rw [Set.ncard_union_eq hd (hs.subset hA) (hs.subset hB)] at hh
  omega

/-- If $A$ reaches more than $N/2$ vertices inside $s$ within $m$ steps, so it does inside every
larger set. -/
private lemma ReachesMajority.mono (h : ReachesMajority G s A N m) (hst : s ⊆ t) :
    ReachesMajority G t A N m := by
  obtain ⟨P, hp, hP, H⟩ := h
  refine ⟨P, hp.trans hst, hP, fun z hz ↦ ?_⟩
  obtain ⟨a, ha, p⟩ := H z hz
  exact ⟨a, ha, p.mono hst⟩

/-- If $A$ and $B$ both reach more than half as many vertices as the finite set $s$ has, within $m$
steps inside subsets $t$ and $u$ of $s$, then some vertex of $A$ is joined to some vertex of $B$ by
a path of length at most $2m$ inside $t \cup u$. -/
private lemma ReachesMajority.exists_shortPath (hs : s.Finite) (ht : t ⊆ s) (hu : u ⊆ s)
    (h : ReachesMajority G t A s.ncard m) (h' : ReachesMajority G u B s.ncard m) :
    ∃ a ∈ A, ∃ b ∈ B, ShortPath G (t ∪ u) (m + m) a b := by
  obtain ⟨P, hp, hP, H⟩ := h
  obtain ⟨Q, hq, hQ, K⟩ := h'
  obtain ⟨x, hx, hx'⟩ := exists_mem_of_majorities hs (hp.trans ht) (hq.trans hu) hP hQ
  obtain ⟨a, ha, p⟩ := H x hx
  obtain ⟨b, hb, q⟩ := K x hx'
  exact ⟨a, ha, b, hb, (p.mono Set.subset_union_left).trans (q.symm.mono Set.subset_union_right)⟩

/-! ### Expanding cores and hubs -/

/-- For every $W \subseteq R$ with $|W| \le 80D^3$ there is a set $C \subseteq R \setminus W$ of
more than $N/2$ vertices such that every vertex of $C$ reaches more than $N/2$ vertices within $d$
steps inside $C$, and such that some nonempty $Y \subseteq C$ has the property that every vertex of
$Y$ has at least two neighbours in $Y$ and stays live (`StaysLive`) for the predicate
`ReachesMajorityAvoiding G R N d`. The number $d$ is called the radius. -/
private def HasExpandingCores (G : SimpleGraph V) (R : Set V) (N d D : ℕ) : Prop :=
  ∀ W ⊆ R, W.ncard ≤ 80 * D ^ 3 → ∃ C ⊆ R \ W, N < 2 * C.ncard ∧
    (∀ y ∈ C, ReachesMajority G C {y} N d) ∧
    ∃ Y ⊆ C, Y.Nonempty ∧ (∀ y ∈ Y, ∃ a ∈ Y, ∃ b ∈ Y, a ≠ b ∧ G.Adj y a ∧ G.Adj y b) ∧
      ∀ y ∈ Y, StaysLive G R W (ReachesMajorityAvoiding G R N d) y

/-- Any two vertices of $A$ are joined by a path of length at most $d$ inside $A$, and for every $W
\subseteq R$ with $|W| \le 80D^3$ the set $A$ reaches more than $N/2$ vertices within $d$ steps
inside $(R \setminus W) \cup A$. The number $d$ is called the radius. -/
private def IsHub (G : SimpleGraph V) (R A : Set V) (N d D : ℕ) : Prop :=
  (∀ a ∈ A, ∀ b ∈ A, ShortPath G A d a b) ∧
    ∀ W ⊆ R, W.ncard ≤ 80 * D ^ 3 → ReachesMajority G ((R \ W) ∪ A) A N d

/-- If a subset $R$ of the finite set $s$ has expanding cores with $N = |s|$ and radius $m$, and $4m
+ 4 \le D$, then $R$ has stable cores for the predicate `ReachesMajorityAvoiding`, with the same $N$
and radius. -/
private lemma HasExpandingCores.hasStableCores (hs : s.Finite) (hr : R ⊆ s)
    (h : HasExpandingCores G R s.ncard m D) (hm : 4 * m + 4 ≤ D) :
    HasStableCores G R D (ReachesMajorityAvoiding G R s.ncard m) := by
  intro W hw hW x hx hl
  obtain ⟨C, hC, _, hreach, Y, hY, hn, deg, safe⟩ := h W hw hW
  have sub : R \ W ⊆ s := Set.sdiff_subset.trans hr
  refine ⟨Y, hY.trans hC, hs.subset (hY.trans (hC.trans sub)), hn, deg, fun y hy ↦ ⟨safe y hy, ?_⟩⟩
  obtain ⟨a, (rfl : a = x), b, (rfl : b = y), p⟩ :=
    ReachesMajority.exists_shortPath hs sub (hC.trans sub) hl (hreach y (hY hy))
  exact (p.mono (Set.union_subset (Set.Subset.refl _) hC)).of_le (by omega)

/-- Let $R$ and $A$ be disjoint subsets of the finite set $s$. If $R$ has expanding cores and $A$ is
a hub for $R$, both with $N = |s|$ and radius $m$, and $4m + 4 \le D$, then $A$ is accessible in $R$
for the predicate `ReachesMajorityAvoiding`, with the same $N$ and radius. -/
private lemma HasExpandingCores.accessible (hs : s.Finite) (hr : R ⊆ s) (ha : A ⊆ s)
    (hd : Disjoint R A) (h : HasExpandingCores G R s.ncard m D) (hm : 4 * m + 4 ≤ D)
    (P : IsHub G R A s.ncard m D) : Accessible G R D (ReachesMajorityAvoiding G R s.ncard m) A := by
  constructor
  · intro W hw hW
    have hW' : W.ncard ≤ 80 * D ^ 3 := by omega
    obtain ⟨C, hC, hbig, reach, _⟩ := h W hw hW'
    obtain ⟨Q, hQ, hq, H⟩ := P.2 W hw hW'
    obtain ⟨y, hy, hy'⟩ := exists_mem_of_majorities hs (hC.trans (Set.sdiff_subset.trans hr))
      (hQ.trans (Set.union_subset (Set.sdiff_subset.trans hr) ha)) hbig hq
    obtain ⟨x, hx, p, hp, lp, sp⟩ := H y hy'
    obtain ⟨z, hz, q, hq, lq, sq, hhit⟩ := exists_path_to_first_mem p hp hy
    obtain ⟨a, haz, v, hv, lv, sv, hlast⟩ := exists_path_to_first_mem q.reverse hq.reverse hx
    have s₁ : ∀ u ∈ v.reverse.support, u ∈ (R \ W) ∪ A := by
      simpa using (show ∀ u ∈ v.support, u ∈ (R \ W) ∪ A from fun u hu ↦
        sp _ (sq (by simpa using sv hu)))
    have s₂ : ∀ u ∈ v.reverse.support, u ∈ C → u = z := by
      simpa using (show ∀ u ∈ v.support, u ∈ C → u = z from fun u hu ↦
        hhit _ (by simpa using sv hu))
    have s₃ : ∀ u ∈ v.reverse.support, u ∈ A → u = a := by simpa using hlast
    have l : v.reverse.length ≤ m := by
      simpa using lv.trans (by simpa using lq.trans lp : q.reverse.length ≤ m)
    have ne : a ≠ z := fun e ↦ Set.disjoint_left.mp hd (hC hz).1 (e ▸ haz)
    have path := hv.reverse
    generalize v.reverse = r at path s₁ s₂ s₃ l
    cases r with
    | nil => exact (ne rfl).elim
    | @cons _ b _ hab r =>
      rw [length_cons] at l
      obtain ⟨pr, hn⟩ := (cons_isPath_iff ..).mp path
      let U := {v | v ∈ r.support} \ {z}
      have sub : U ⊆ R \ W := by
        intro u hu
        have hu' : u ∈ (Walk.cons hab r).support := List.mem_cons_of_mem _ hu.1
        exact (s₁ _ hu').resolve_right (fun h ↦ hn ((s₃ _ hu' h) ▸ hu.1))
      have avoid : C ⊆ R \ (W ∪ U) := by
        intro u hu
        refine ⟨(hC hu).1, fun e ↦ e.elim (hC hu).2 fun h' ↦ ?_⟩
        exact h'.2 (s₂ _ (List.mem_cons_of_mem _ h'.1) hu)
      refine ⟨a, haz, b, z, U, r.length, hab, sub, ?_, avoid hz, (reach _ hz).mono avoid,
        by omega, r, pr, rfl, ?_⟩
      · have hh := Set.ncard_le_ncard (s := U) Set.sdiff_subset r.support.finite_toSet
        rw [ncard_support_of_isPath r pr] at hh; omega
      intro u hu
      by_cases e : u = z
      · exact .inl e
      · exact .inr ⟨hu, e⟩
  · intro W hw hW x hx hl
    have sub : R \ W ⊆ s := Set.sdiff_subset.trans hr
    obtain ⟨b, (rfl : b = x), a, ha', p, hp, lp, sp⟩ := ReachesMajority.exists_shortPath hs sub
      (Set.union_subset sub ha) hl (P.2 W hw hW)
    obtain ⟨y, hy, q, hq, lq, sq, hh⟩ := exists_path_to_first_mem p hp ha'
    let U := {v | v ∈ q.support} \ A
    have usub : U ⊆ R \ W := by
      intro u hu
      exact (sp _ (sq hu.1)).elim id fun h ↦ h.resolve_right hu.2
    refine ⟨U, usub, ?_, fun a ha ↦ ?_⟩
    · have hh' := Set.ncard_le_ncard (s := U) Set.sdiff_subset q.support.finite_toSet
      rw [ncard_support_of_isPath q hq] at hh'; omega
    have hq' : ShortPath G (U ∪ A) (m + m) b y := by
      refine ⟨q, hq, lq.trans lp, fun u hu ↦ ?_⟩
      by_cases e : u ∈ A
      · exact .inr e
      exact .inl ⟨hu, e⟩
    obtain ⟨r, pr, lr, sr⟩ := hq'.trans ((P.1 _ hy _ ha).mono Set.subset_union_right)
    exact ⟨_, by omega, r, pr, rfl, sr⟩

/-! ### Robustly expanding sets -/

/-- Every vertex of $C$ reaches more than $N/2$ vertices within $m$ steps inside $C$, and for every
finite set $F$ and every $A \subseteq C$ disjoint from $F$ with $|A| \ge t(|F| + 1)$ the set $A$
reaches more than $N/2$ vertices within $m$ steps inside $C \setminus F$. The number $m$ is called
the radius and $t$ the factor. -/
private def SpreadsFast (G : SimpleGraph V) (C : Set V) (N m t : ℕ) : Prop :=
  (∀ x ∈ C, ReachesMajority G C {x} N m) ∧
  ∀ A ⊆ C, ∀ F : Set V, F.Finite → Disjoint A F → t * (F.ncard + 1) ≤ A.ncard →
    ReachesMajority G (C \ F) A N m

/-- The finite set $s$ has more than $2M$ vertices, the radius $m$ satisfies $4m + 4 \le D$, after
deletion of at most $M$ vertices the rest of $s$ has a subset with more than half of the vertices of
$s$ that spreads fast with radius $m$ and factor $t$, and after deletion of a set $W$ with $|W| +
80D^3 \le M$ the rest of $s$ has expanding cores with radius $m$. -/
private structure RobustlyExpanding (G : SimpleGraph V) (s : Set V) (D m t M : ℕ) : Prop where
  /-- The set is finite. -/
  finite : s.Finite
  /-- The set has more than $2M$ vertices. -/
  two_mul_lt : 2 * M < s.ncard
  /-- The radius satisfies $4m + 4 \le D$. -/
  radius_le : 4 * m + 4 ≤ D
  /-- After deletion of at most $M$ vertices of $s$ the rest has a subset with more than half of the
  vertices of $s$ that spreads fast. -/
  spreadsFast : ∀ W ⊆ s, W.ncard ≤ M → ∃ C ⊆ s \ W, s.ncard < 2 * C.ncard ∧
    SpreadsFast G C s.ncard m t
  /-- After deletion of a set $W$ with $|W| + 80D^3 \le M$, the rest of $s$ has expanding cores. -/
  expandingCores : ∀ W ⊆ s, W.ncard + 80 * D ^ 3 ≤ M → HasExpandingCores G (s \ W) s.ncard m D

/-- Let $C$ be a subset of the finite set $s$ that has more than half of its vertices and spreads
fast, with $N = |s|$, radius $m$ and some factor. If $1 \le i \le |s|/2$, then $C$ has a subset of
at least $i$ and at most $i(2m + 1)$ vertices, any two of which are joined by a path of length at
most $4m$ inside it. -/
private lemma SpreadsFast.exists_connected_subset (hs : s.Finite) (hC : C ⊆ s)
    (h : SpreadsFast G C s.ncard m n) (hc : s.ncard < 2 * C.ncard) (hi : 1 ≤ i)
    (hi' : 2 * i ≤ s.ncard) :
    ∃ A ⊆ C, i ≤ A.ncard ∧ A.ncard ≤ i * (2 * m + 1) ∧
      ∀ a ∈ A, ∀ b ∈ A, ShortPath G A (4 * m) a b := by
  classical
  obtain ⟨P, hp, _, hP⟩ := Set.exists_subset_ncard_eq (s := C) (k := i) (by omega)
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (show P.ncard ≠ 0 by omega)
  have H (y : P) : ∃ p : G.Walk x y.val, p.IsPath ∧ p.length ≤ m + m ∧ {v | v ∈ p.support} ⊆ C := by
    obtain ⟨a, (rfl : a = x), b, (e : b = y.val), p, hp', hl, hsub⟩ :=
      ReachesMajority.exists_shortPath hs hC hC (h.1 _ (hp hx)) (h.1 _ (hp y.property))
    subst b
    exact ⟨p, hp', hl, fun z hz ↦ (hsub z hz).elim id id⟩
  choose p pp lp sp using H
  let A := ⋃ y, {v | v ∈ (p y).support}
  have sub : A ⊆ C := Set.iUnion_subset sp
  have subP : P ⊆ A := fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, (p ⟨y, hy⟩).end_mem_support⟩
  refine ⟨A, sub, hP ▸ Set.ncard_le_ncard subP (hs.subset (sub.trans hC)), ?_, ?_⟩
  · have := (hs.subset (hp.trans hC)).fintype
    calc
      _ ≤ ∑ y, {v | v ∈ (p y).support}.ncard := Set.ncard_iUnion_le_of_fintype _
      _ ≤ ∑ _y : P, (2 * m + 1) := sum_le_sum fun y _ ↦ by
        rw [ncard_support_of_isPath _ (pp y)]; have := lp y; omega
      _ = i * (2 * m + 1) := by simp [← Set.fintypeCard_eq_ncard, ← hP]
  · have H' (a : V) (ha : a ∈ A) : ShortPath G A (m + m) x a := by
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp ha
      refine ⟨(p y).takeUntil a hy, (pp y).takeUntil hy,
        ((p y).length_takeUntil_le_length hy).trans (lp y), fun z hz ↦ ?_⟩
      exact Set.mem_iUnion.mpr ⟨y, (p y).support_takeUntil_subset_support hy hz⟩
    intro a ha b hb
    exact ((H' _ ha).symm.trans (H' _ hb)).of_le (by omega)

/-- Let $s$ be robustly expanding with radius $m$ and factor $n$ under the deletion of $M$ vertices,
let $16m + 4 \le D$, $b = 2m + 1$ and $E = 80D^3$, and let $i$, $j$, $l$ be positive with $n(E + 1)
\le l$, $n(lb + E + 1) \le j$, $n(jb + lb + E + 1) \le i$ and $ib + jb + lb + E \le M$. Then $s$
contains an accessible triple with parameter $D$. -/
private lemma RobustlyExpanding.accessibleTriple (h : RobustlyExpanding G s D m n M)
    (hD : 16 * m + 4 ≤ D) {i j l : ℕ} (hi : 0 < i) (hj : 0 < j) (hl : 0 < l)
    (h1 : n * (80 * D ^ 3 + 1) ≤ l) (h2 : n * (l * (2 * m + 1) + 80 * D ^ 3 + 1) ≤ j)
    (h3 : n * (j * (2 * m + 1) + l * (2 * m + 1) + 80 * D ^ 3 + 1) ≤ i)
    (h4 : i * (2 * m + 1) + j * (2 * m + 1) + l * (2 * m + 1) + 80 * D ^ 3 ≤ M) :
    AccessibleTriple G s D := by
  have hs := h.finite
  have big := h.two_mul_lt
  have ii := Nat.le_mul_of_pos_right i (by omega : 0 < 2 * m + 1)
  have jj := Nat.le_mul_of_pos_right j (by omega : 0 < 2 * m + 1)
  have ll := Nat.le_mul_of_pos_right l (by omega : 0 < 2 * m + 1)
  obtain ⟨U, hU, bu, hu⟩ := h.spreadsFast ∅ (by simp) (by simp)
  have us : U ⊆ s := hU.trans Set.sdiff_subset
  obtain ⟨X, xu, xl, xb, xc⟩ := hu.exists_connected_subset hs us bu hi (by omega)
  have xs := xu.trans us
  obtain ⟨T, hT, bt, ht⟩ := h.spreadsFast X xs (by omega)
  have ts : T ⊆ s := hT.trans Set.sdiff_subset
  obtain ⟨Y, yt, yl, yb, yc⟩ := ht.exists_connected_subset hs ts bt hj (by omega)
  have ys := yt.trans ts
  have xy : Disjoint X Y := Set.disjoint_left.mpr fun _ hx hy ↦ (hT (yt hy)).2 hx
  have bxy := Set.ncard_union_le X Y
  obtain ⟨V', hV, bv, hv⟩ := h.spreadsFast (X ∪ Y) (Set.union_subset xs ys) (by omega)
  have vs : V' ⊆ s := hV.trans Set.sdiff_subset
  obtain ⟨Z, zv, zl, zb, zc⟩ := hv.exists_connected_subset hs vs bv hl (by omega)
  have zs := zv.trans vs
  have xz : Disjoint X Z := Set.disjoint_left.mpr fun _ hx hz ↦ (hV (zv hz)).2 (.inl hx)
  have yz : Disjoint Y Z := Set.disjoint_left.mpr fun _ hy hz ↦ (hV (zv hz)).2 (.inr hy)
  let R := s \ (X ∪ Y ∪ Z)
  have rs : R ⊆ s := Set.sdiff_subset
  have hr : Disjoint R (X ∪ Y ∪ Z) := Set.disjoint_left.mpr fun _ h ↦ h.2
  have sub := Set.union_subset (Set.union_subset xs ys) zs
  have bxyz := Set.ncard_union_le (X ∪ Y) Z
  have base := h.expandingCores _ sub (by omega)
  have wave : HasExpandingCores G R s.ncard (4 * m) D := by
    intro W hw hW
    obtain ⟨C, hC, hbig, reach, Y', hY, hne, deg, good⟩ := base W hw hW
    have inc : ∀ {S A : Set V}, ReachesMajority G S A s.ncard m → ReachesMajority G S A s.ncard
      (4 * m) := by
      rintro S A ⟨P, hp, bp, H⟩
      refine ⟨P, hp, bp, fun x hx ↦ ?_⟩
      obtain ⟨a, ha, p⟩ := H x hx
      exact ⟨a, ha, p.of_le (by omega)⟩
    exact ⟨C, hC, hbig, fun y hy ↦ inc (reach y hy), Y', hY, hne, deg,
      fun y hy g hg P Q hp hq ↦ inc (good y hy g hg P Q hp hq)⟩
  have port (C A F : Set V) (h : SpreadsFast G C s.ncard m n) (hc : A ⊆ C)
      (hc' : ∀ a ∈ A, ∀ b ∈ A, ShortPath G A (4 * m) a b) (hd : Disjoint A F)
      (ha : Disjoint R A) (hh : C \ F ⊆ R ∪ A) (hbound : n * (F.ncard + 80 * D ^ 3 + 1) ≤ A.ncard)
      (hfin : F.Finite) : IsHub G R A s.ncard (4 * m) D := by
    refine ⟨hc', fun W hw hW ↦ ?_⟩
    have hb := Set.ncard_union_le F W
    have hp := h.2 _ hc (F ∪ W) (hfin.union (hs.subset (hw.trans rs))) (Disjoint.union_right hd
      (ha.symm.mono_right hw))
      ((Nat.mul_le_mul_left _ (by omega : (F ∪ W).ncard + 1 ≤ F.ncard + 80 * D ^ 3 + 1)).trans
        hbound)
    have hsub : C \ (F ∪ W) ⊆ (R \ W) ∪ A := by
      intro z hz
      exact (hh ⟨hz.1, fun he ↦ hz.2 (.inl he)⟩).imp_left fun he ↦ ⟨he, fun e ↦ hz.2 (.inr e)⟩
    obtain ⟨P, hp, bp, H⟩ := hp.mono hsub
    refine ⟨P, hp, bp, fun x hx ↦ ?_⟩
    obtain ⟨a, ha, p⟩ := H x hx
    exact ⟨a, ha, p.of_le (by omega)⟩
  have rx := hr.mono_right (Set.subset_union_left.trans Set.subset_union_left)
  have ry := hr.mono_right (Set.subset_union_right.trans Set.subset_union_left)
  have rz := hr.mono_right Set.subset_union_right
  refine ⟨X, Y, Z, R, ReachesMajorityAvoiding G R s.ncard (4 * m), xy, xz, yz, hr,
    Set.union_subset rs sub,
    wave.hasStableCores hs rs (by omega), wave.accessible hs rs xs rx (by omega) ?_,
    wave.accessible hs rs ys ry (by omega) ?_, wave.accessible hs rs zs rz (by omega) ?_⟩
  · refine port U X (Y ∪ Z) hu xu xc (Disjoint.union_right xy xz) rx ?_ ?_
      (hs.subset (Set.union_subset ys zs))
    · intro a ha
      by_cases he : a ∈ X
      · exact .inr he
      exact .inl ⟨us ha.1, fun e ↦ e.elim (fun e' ↦ e'.elim he (fun q ↦ ha.2 (.inl q)))
        fun q ↦ ha.2 (.inr q)⟩
    · have := Set.ncard_union_le Y Z
      exact (Nat.mul_le_mul_left n (by omega : (Y ∪ Z).ncard + 80 * D ^ 3 + 1 ≤
        j * (2 * m + 1) + l * (2 * m + 1) + 80 * D ^ 3 + 1)).trans (h3.trans xl)
  · refine port T Y Z ht yt yc yz ry ?_ ?_ (hs.subset zs)
    · intro a ha
      by_cases he : a ∈ Y
      · exact .inr he
      exact .inl ⟨(hT ha.1).1, fun e ↦ e.elim (fun e' ↦ e'.elim (hT ha.1).2 he) ha.2⟩
    · exact (Nat.mul_le_mul_left n (by omega : Z.ncard + 80 * D ^ 3 + 1 ≤
        l * (2 * m + 1) + 80 * D ^ 3 + 1)).trans (h2.trans yl)
  · refine port V' Z ∅ hv zv zc (by simp) rz ?_ ?_ Set.finite_empty
    · intro a ha
      by_cases he : a ∈ Z
      · exact .inr he
      exact .inl ⟨(hV ha.1).1, fun e ↦ e.elim (hV ha.1).2 he⟩
    · simpa using h1.trans zl

/-! ### Growth of the reached sets -/

/-- The set of vertices that are joined to a vertex of $A$ by a path of length at most $i$ with all
vertices in $C$. -/
private def reachedSet (G : SimpleGraph V) (C A : Set V) (i : ℕ) : Set V :=
  {z | ∃ a ∈ A, ShortPath G C i a z}

/-- The vertices reached inside $s$ lie in $s$. -/
private lemma reachedSet_subset : reachedSet G s A i ⊆ s := by
  rintro z ⟨a, _, p, _, _, hs⟩
  exact hs z p.end_mem_support

/-- A set $A \subseteq s$ is contained in the set reached from it inside $s$. -/
private lemma subset_reachedSet (h : A ⊆ s) : A ⊆ reachedSet G s A i := by
  intro z hz
  exact ⟨z, hz, .nil, by simp, by simp, by simpa using h hz⟩

/-- The set reached within $i$ steps increases with $i$. -/
private lemma reachedSet_mono (h : i ≤ j) : reachedSet G s A i ⊆ reachedSet G s A j := by
  rintro z ⟨a, ha, p⟩
  exact ⟨a, ha, p.of_le h⟩

/-- A vertex reached from $x$ within $i$ steps inside $s$ is joined to $x$ by a path of length at
most $i$ inside the set reached from $x$ within $i$ steps. -/
private lemma shortPath_reachedSet (h : z ∈ reachedSet G s {x} i) :
    ShortPath G (reachedSet G s {x} i) i x z := by
  classical
  obtain ⟨a, (rfl : a = x), p, hp, hl, hs⟩ := h
  refine ⟨p, hp, hl, fun w hw ↦ ⟨a, rfl, p.takeUntil w hw, hp.takeUntil hw,
    (p.length_takeUntil_le_length hw).trans hl, fun v hv ↦ hs v
      (p.support_takeUntil_subset_support hw hv)⟩⟩

/-- Let $B$ be the set reached from $A$ within $i$ steps inside $s \setminus F$, for a finite set
$s$, and $E$ the set of vertices of $s \setminus B$ with a neighbour in $B$. Then $|B| + |E|$ is at
most the number of vertices reached within $i + 1$ steps plus $|E \cap F|$. -/
private lemma ncard_reachedSet_add_boundary_le (hs : s.Finite) (F : Set V) (A : Set V) (i : ℕ) :
    (reachedSet G (s \ F) A i).ncard +
      (s ∩ G.externalNeighborSet (reachedSet G (s \ F) A i)).ncard ≤
      (reachedSet G (s \ F) A (i + 1)).ncard +
        (s ∩ G.externalNeighborSet (reachedSet G (s \ F) A i) ∩ F).ncard := by
  let B := reachedSet G (s \ F) A i
  let E := s ∩ G.externalNeighborSet B
  have bs : B ⊆ s := reachedSet_subset.trans Set.sdiff_subset
  have es : E ⊆ s := fun _ h ↦ h.1
  have hsub : B ∪ E ⊆ reachedSet G (s \ F) A (i + 1) ∪ (E ∩ F) := by
    rintro z (h | h)
    · exact .inl (reachedSet_mono (Nat.le_succ i) h)
    by_cases hz : z ∈ F
    · exact .inr ⟨h, hz⟩
    obtain ⟨x, ⟨a, ha, p⟩, e⟩ := h.2.2
    have hx := reachedSet_subset (show x ∈ B from ⟨a, ha, p⟩)
    have q : ShortPath G (s \ F) 1 x z := ⟨e.toWalk, IsPath.of_adj e, by simp,
      by simp [SimpleGraph.Adj.toWalk, hx.1, hx.2, h.1, hz]⟩
    exact .inl ⟨a, ha, p.trans q⟩
  have ds : Disjoint B E := Set.disjoint_left.mpr fun _ h h' ↦ h'.2.1 h
  rw [← Set.ncard_union_eq ds (hs.subset bs) (hs.subset es)]
  exact (Set.ncard_le_ncard hsub (hs.subset (Set.union_subset
    (reachedSet_subset.trans Set.sdiff_subset) (Set.inter_subset_left.trans es)))).trans
      (Set.ncard_union_le _ _)

/-- An edge-Lipschitz function on $s$ increases by at most $n$ from the end to the start of a walk
of length $n$ inside $s$. -/
private lemma EdgeLipschitz.le_add_length {l : V → ℕ} (h : EdgeLipschitz G s l) (p : G.Walk x y)
    (hp : {v | v ∈ p.support} ⊆ s) : l x ≤ l y + p.length := by
  induction p with
  | nil => simp
  | @cons a b c e p ih =>
    have hsub : {v | v ∈ p.support} ⊆ s := fun _ hz ↦ hp (List.mem_cons_of_mem _ hz)
    have := h a (hp (List.mem_cons.mpr (.inl rfl))) b (hsub p.start_mem_support) e
    have := ih hsub
    rw [length_cons]; omega

/-- Let $l$ be edge-Lipschitz on a set that contains the finite set $s$ and injective on $P$ and on
$Q$, and let $F$ be $P \cup Q$ without $x$. Then at most $4i + 6$ vertices of $F$ are vertices of
$s$ outside the set reached from $x$ within $i$ steps inside $s \setminus F$ with a neighbour in it.
-/
private lemma ncard_boundary_inter_le (hs : s.Finite) (ht : s ⊆ t) {l : V → ℕ}
    (h : EdgeLipschitz G t l) {P Q : Set V} (hp : Set.InjOn l P) (hq : Set.InjOn l Q) (x : V)
    (i : ℕ) :
    let F := (P ∪ Q) \ {x}
    (s ∩ G.externalNeighborSet (reachedSet G (s \ F) {x} i) ∩ F).ncard ≤ 4 * i + 6 := by
  classical
  intro F
  let E := s ∩ G.externalNeighborSet (reachedSet G (s \ F) {x} i)
  have bound (B : Set V) (hb : Set.InjOn l B) : (E ∩ B).ncard ≤ 2 * i + 3 := by
    have sub : l '' (E ∩ B) ⊆ ↑(Icc (l x - (i + 1)) (l x + (i + 1))) := by
      rintro _ ⟨z, ⟨hz, _⟩, rfl⟩
      obtain ⟨w, ⟨a, (rfl : a = x), p, _, hl, hs'⟩, e⟩ := hz.2.2
      have st : {v | v ∈ p.support} ⊆ t := fun v hv ↦ ht (hs' v hv).1
      have := h.le_add_length p st
      have rt : {v | v ∈ p.reverse.support} ⊆ t := by simpa using st
      have hr := h.le_add_length p.reverse rt
      rw [length_reverse] at hr
      have := h w (st p.end_mem_support) z (ht hz.1) e
      have := h z (ht hz.1) w (st p.end_mem_support) e.symm
      exact mem_Icc.mpr (by omega)
    have hh := Set.ncard_le_ncard sub (finite_toSet _)
    rw [(hb.mono Set.inter_subset_right).ncard_image, Set.ncard_coe_finset, Nat.card_Icc] at hh
    omega
  have fin : E.Finite := hs.subset fun _ h ↦ h.1
  have sub : E ∩ F ⊆ E ∩ P ∪ E ∩ Q := fun _ hz ↦ hz.2.1.imp (fun hp ↦ ⟨hz.1, hp⟩)
    (fun hq ↦ ⟨hz.1, hq⟩)
  have hh := (Set.ncard_le_ncard sub (fin.subset (Set.union_subset Set.inter_subset_left
    Set.inter_subset_left))).trans (Set.ncard_union_le _ _)
  have := bound P hp; have := bound Q hq
  exact hh.trans (by omega)

/-- Let $b$ be a nondecreasing sequence of natural numbers with $b(0) > 0$ and $b(i) \le n\,(b(i+1)
- b(i))$ whenever $2b(i) \le N$. If $N < 2^m$, then $N < 2b(mn)$. -/
private lemma lt_two_mul_of_growth (b : ℕ → ℕ) (hb : 0 < b 0) (hm : ∀ i, b i ≤ b (i + 1))
    (h : ∀ i, 2 * b i ≤ N → b i ≤ n * (b (i + 1) - b i)) (big : N < 2 ^ m) : N < 2 * b (m * n) := by
  by_contra! hend
  have half (i : ℕ) (hi : i ≤ m * n) : 2 * b i ≤ N :=
    (Nat.mul_le_mul_left _ (monotone_nat_of_le_succ hm hi)).trans hend
  have bound (j : ℕ) (hj : j ≤ m) : 2 ^ j ≤ b (j * n) := by
    induction j with
    | zero => simpa
    | succ j ih =>
      have hsub (r : ℕ) (hr : r ≤ n) : r * b (j * n) + n * b (j * n) ≤ n * b (j * n + r) := by
        induction r with
        | zero => simp
        | succ r ih =>
          have hh : j * n + r ≤ m * n := by
            have := Nat.mul_le_mul_right n hj
            rw [Nat.succ_mul] at this; omega
          have h1 := h _ (half _ hh)
          have h2 := monotone_nat_of_le_succ hm (show j * n ≤ j * n + r by omega)
          have h3 := hm (j * n + r)
          rw [Nat.mul_sub] at h1
          have h4 := Nat.mul_le_mul_left n h3
          have := ih (by omega)
          rw [Nat.succ_mul, ← Nat.add_assoc]
          omega
      have hh := hsub n le_rfl
      have h1 := h 0 (half _ (Nat.zero_le _))
      have hn : 0 < n := Nat.pos_of_ne_zero fun e ↦ by simp [e] at h1; omega
      have := ih (by omega)
      rw [pow_succ, Nat.succ_mul]
      apply le_trans (Nat.mul_le_mul_right 2 this)
      apply Nat.le_of_mul_le_mul_left _ hn
      nlinarith
  have := bound m le_rfl; omega

/-! ### Expansion of the boundary -/

/-- Every $A \subseteq s$ with $2|A| \le N$ satisfies $|A| \le n\,|\partial A|$, where $\partial A$
is the set of vertices of $s \setminus A$ with a neighbour in $A$. -/
def BoundaryExpands (G : SimpleGraph V) (s : Set V) (N n : ℕ) : Prop :=
  ∀ A ⊆ s, 2 * A.ncard ≤ N → A.ncard ≤ n * (s ∩ G.externalNeighborSet A).ncard

/-- Every $A \subseteq s$ with $x \in A$ and $2|A| \le N$, all of whose vertices are joined to $x$
by paths inside $A$, satisfies $400|A| \le |\partial A|^2$, where $\partial A$ is the set of
vertices of $s \setminus A$ with a neighbour in $A$. -/
def ExpandsStronglyAt (G : SimpleGraph V) (s : Set V) (N : ℕ) (x : V) : Prop :=
  ∀ A ⊆ s, x ∈ A → (∀ z ∈ A, ∃ r, ShortPath G A r x z) → 2 * A.ncard ≤ N →
    400 * A.ncard ≤ (s ∩ G.externalNeighborSet A).ncard ^ 2

/-- Let the finite set $s$ satisfy `BoundaryExpands G s N n`, let $N < 2^m$ and let $A \subseteq s
\setminus F$ be nonempty. Suppose that for every $i$ for which the set $B$ reached from $A$ within
$i$ steps inside $s \setminus F$ has at most $N/2$ vertices, at most half of the vertices of $s
\setminus B$ with a neighbour in $B$ lie in $F$. Then $A$ reaches more than $N/2$ vertices within
$2mn$ steps inside $s \setminus F$. -/
private lemma reachesMajority_of_boundary (hs : s.Finite) (h : BoundaryExpands G s N n) {F : Set V}
    (ha : A ⊆ s \ F) (hne : A.Nonempty) (big : N < 2 ^ m)
    (loss : ∀ i, let B := reachedSet G (s \ F) A i; 2 * B.ncard ≤ N →
      2 * (s ∩ G.externalNeighborSet B ∩ F).ncard ≤ (s ∩ G.externalNeighborSet B).ncard) :
    ReachesMajority G (s \ F) A N (m * (2 * n)) := by
  have sub : ∀ i, reachedSet G (s \ F) A i ⊆ s := fun _ ↦ reachedSet_subset.trans Set.sdiff_subset
  refine ⟨_, reachedSet_subset (G := G) (A := A) (i := m * (2 * n)), ?_, fun _ h ↦ h⟩
  refine lt_two_mul_of_growth _ (Set.ncard_pos (hs.subset (sub 0)) |>.mpr
    (hne.mono (subset_reachedSet ha)))
    (fun i ↦ Set.ncard_le_ncard (reachedSet_mono (Nat.le_succ i)) (hs.subset (sub _))) ?_ big
  intro i hi
  have := loss i hi
  have := ncard_reachedSet_add_boundary_le (G := G) hs F A i
  apply (h _ (sub i) hi).trans
  rw [mul_comm 2 n, mul_assoc]
  apply Nat.mul_le_mul_left
  dsimp only at *
  omega

/-- If the finite set $s$ satisfies `BoundaryExpands G s N n` with $n > 0$ and $N < 2^m$, then it
spreads fast with radius $2mn$ and factor $2n$. -/
private lemma BoundaryExpands.spreadsFast (hs : s.Finite) (h : BoundaryExpands G s N n) (hn : 0 < n)
    (big : N < 2 ^ m) : SpreadsFast G s N (m * (2 * n)) (2 * n) := by
  constructor
  · intro x hx
    have h' : {x} ⊆ s \ (∅ : Set V) := by simpa
    simpa using reachesMajority_of_boundary hs h h' (Set.singleton_nonempty _) big (by simp)
  intro A hA F hf hd ha
  have hsub : A ⊆ s \ F := fun _ hx ↦ ⟨hA hx, Set.disjoint_left.mp hd hx⟩
  have hne := Set.nonempty_of_ncard_ne_zero (show A.ncard ≠ 0 from
    (lt_of_lt_of_le (by positivity) ha).ne')
  apply reachesMajority_of_boundary hs h hsub hne big
  intro i B hi
  have hB : B ⊆ s := reachedSet_subset.trans Set.sdiff_subset
  have h1 := Set.ncard_le_ncard (show A ⊆ B from subset_reachedSet hsub) (hs.subset hB)
  have h2 := h B hB hi
  apply Nat.le_of_mul_le_mul_left _ hn
  have := Nat.mul_le_mul_left (2 * n) (Set.ncard_le_ncard
    (show s ∩ G.externalNeighborSet B ∩ F ⊆ F from Set.inter_subset_right) hf)
  nlinarith

/-- Let the finite set $s \subseteq R \setminus W$ satisfy `BoundaryExpands G s N n` and
`ExpandsStronglyAt G s N x` for a vertex $x \in s$, and let $N < 2^m$. Then $x$ stays live in $R
\setminus W$ (`StaysLive`) for the predicate `ReachesMajorityAvoiding` with radius $2mn$. -/
private lemma BoundaryExpands.staysLive (hs : s.Finite) (h : BoundaryExpands G s N n)
    (big : N < 2 ^ m) (sub : s ⊆ R \ W) (hx : x ∈ s) (ha : ExpandsStronglyAt G s N x) :
    StaysLive G R W (ReachesMajorityAvoiding G R N (m * (2 * n))) x := by
  intro l hl P Q hp hq
  let F := (P ∪ Q) \ {x}
  have H : s \ F ⊆ R \ (W ∪ F) := fun _ hz ↦ ⟨(sub hz.1).1, fun e ↦ e.elim (sub hz.1).2 hz.2⟩
  have hstart : {x} ⊆ s \ F := Set.singleton_subset_iff.mpr ⟨hx, fun e ↦ e.2 rfl⟩
  refine ReachesMajority.mono (reachesMajority_of_boundary hs h hstart
    (Set.singleton_nonempty _) big ?_) H
  let B := fun i ↦ reachedSet G (s \ F) {x} i
  have bs (i) : B i ⊆ s := reachedSet_subset.trans Set.sdiff_subset
  have hx' (i) : x ∈ B i := subset_reachedSet hstart rfl
  have grow (i) (hi : 2 * (B i).ncard ≤ N) (sq : (i + 1) ^ 2 ≤ (B i).ncard) :
      20 * (i + 1) ≤ (s ∩ G.externalNeighborSet (B i)).ncard := by
    have he := ha _ (bs i) (hx' i) (fun _ hz ↦ ⟨i, shortPath_reachedSet hz⟩) hi
    nlinarith
  have loss (i) : (s ∩ G.externalNeighborSet (B i) ∩ F).ncard ≤ 4 * i + 6 :=
    ncard_boundary_inter_le hs sub hl hp hq x i
  have sq (i) (hi : 2 * (B i).ncard ≤ N) : (i + 1) ^ 2 ≤ (B i).ncard := by
    induction i with
    | zero => have := (Set.ncard_pos (hs.subset (bs 0))).mpr ⟨_, hx' 0⟩; norm_num; omega
    | succ i ih =>
      have he : (B i).ncard ≤ (B (i + 1)).ncard := Set.ncard_le_ncard
        (reachedSet_mono (Nat.le_succ i)) (hs.subset (bs _))
      have hh : 2 * (B i).ncard ≤ N := by omega
      have h1 := ih hh
      have h2 := grow i hh h1
      have h3 := loss i
      have h4 : (B i).ncard + (s ∩ G.externalNeighborSet (B i)).ncard ≤
          (B (i + 1)).ncard + (s ∩ G.externalNeighborSet (B i) ∩ F).ncard :=
            ncard_reachedSet_add_boundary_le hs F {x} i
      nlinarith
  intro i _ hi
  exact (Nat.mul_le_mul_left 2 (loss i)).trans ((show 2 * (4 * i + 6) ≤ 20 * (i + 1) by omega).trans
    (grow i hi (sq i hi)))

/-! ### Resiliently expanding sets -/

/-- For every $W \subseteq s$ with at most $M$ vertices there is a set $C \subseteq s \setminus W$
with more than half of the vertices of $s$ that satisfies `BoundaryExpands G C s.ncard n` and has a
nonempty subset $Y$ such that every vertex $y \in Y$ has at least two neighbours in $Y$ and
satisfies `ExpandsStronglyAt G C s.ncard y`. We say that $s$ is *resiliently expanding* with factor
$n$ under the deletion of $M$ vertices. -/
def ResilientlyExpanding (G : SimpleGraph V) (s : Set V) (n M : ℕ) : Prop :=
  ∀ W ⊆ s, W.ncard ≤ M → ∃ C ⊆ s \ W, s.ncard < 2 * C.ncard ∧ BoundaryExpands G C s.ncard n ∧
    ∃ Y ⊆ C, Y.Nonempty ∧ (∀ y ∈ Y, ∃ a ∈ Y, ∃ b ∈ Y, a ≠ b ∧ G.Adj y a ∧ G.Adj y b) ∧
    ∀ y ∈ Y, ExpandsStronglyAt G C s.ncard y

/-- If the finite set $s$ is resiliently expanding with factor $n > 0$ under the deletion of $M$
vertices, $2M < |s| < 2^m$ and $8mn + 4 \le D$, then it is robustly expanding with radius $2mn$ and
factor $2n$ under the deletion of $M$ vertices. -/
private lemma ResilientlyExpanding.robustlyExpanding (hs : s.Finite)
    (h : ResilientlyExpanding G s n M) (hn : 0 < n) (big : s.ncard < 2 ^ m) (hg : 2 * M < s.ncard)
    (hD : 4 * (m * (2 * n)) + 4 ≤ D) : RobustlyExpanding G s D (m * (2 * n)) (2 * n) M := by
  refine ⟨hs, hg, hD, ?_, ?_⟩
  · intro W hw hW
    obtain ⟨C, hc, hbig, he, _⟩ := h W hw hW
    exact ⟨C, hc, hbig, he.spreadsFast (hs.subset (hc.trans Set.sdiff_subset)) hn big⟩
  intro W hw hW F hf hF
  have hsize : (W ∪ F).ncard ≤ M := by have := Set.ncard_union_le W F; omega
  obtain ⟨C, hc, hbig, he, Y, hy, hne, deg, st⟩ := h (W ∪ F)
    (Set.union_subset hw (hf.trans Set.sdiff_subset)) hsize
  have hf' := hs.subset (hc.trans Set.sdiff_subset)
  have sub : C ⊆ (s \ W) \ F := fun z hz ↦
    ⟨⟨(hc hz).1, fun e ↦ (hc hz).2 (.inl e)⟩, fun e ↦ (hc hz).2 (.inr e)⟩
  exact ⟨C, sub, hbig, (he.spreadsFast hf' hn big).1, Y, hy, hne, deg, fun y h ↦
    he.staysLive hf' big sub (hy h) (st y h)⟩

/-- The number $2mn$, from which `routeScale` and `deletionBudget` are formed. -/
def spreadRadius (m n : ℕ) : ℕ := m * (2 * n)

/-- The number $32mn + 4$, the parameter of the accessible triple in
`ResilientlyExpanding.accessibleTriple`. -/
def routeScale (m n : ℕ) : ℕ := 16 * spreadRadius m n + 4

/-- The number of vertices whose deletion is allowed in `ResilientlyExpanding.accessibleTriple`,
polynomial in $m$ and $n$: with $D = 32mn + 4$, $b = 4mn + 1$, $l = 2n(80D^3 + 1)$, $j = 2n(lb +
80D^3 + 1)$ and $i = 2n(jb + lb + 80D^3 + 1)$ it is $ib + jb + lb + 80D^3$. -/
def deletionBudget (m n : ℕ) : ℕ :=
  let D := routeScale m n
  let b := 2 * spreadRadius m n + 1
  let l := 2 * n * (80 * D ^ 3 + 1)
  let j := 2 * n * (l * b + 80 * D ^ 3 + 1)
  let i := 2 * n * (j * b + l * b + 80 * D ^ 3 + 1)
  i * b + j * b + l * b + 80 * D ^ 3

/-- If the finite set $s$ is resiliently expanding with factor $n > 0$ under the deletion of
`deletionBudget m n` vertices, has fewer than $2^m$ vertices and more than twice `deletionBudget m
n`, then it contains an accessible triple with parameter `routeScale m n`. -/
lemma ResilientlyExpanding.accessibleTriple (hs : s.Finite)
    (h : ResilientlyExpanding G s n (deletionBudget m n)) (hn : 0 < n) (big : s.ncard < 2 ^ m)
    (hg : 2 * deletionBudget m n < s.ncard) : AccessibleTriple G s (routeScale m n) := by
  have H := h.robustlyExpanding hs hn big hg (D := routeScale m n)
    (by unfold routeScale spreadRadius; omega)
  let D := routeScale m n
  let b := 2 * spreadRadius m n + 1
  let l := 2 * n * (80 * D ^ 3 + 1)
  let j := 2 * n * (l * b + 80 * D ^ 3 + 1)
  let i := 2 * n * (j * b + l * b + 80 * D ^ 3 + 1)
  exact H.accessibleTriple le_rfl (i := i) (j := j) (l := l)
    (by unfold i; positivity)
    (by unfold j; positivity) (by unfold l; positivity) le_rfl le_rfl le_rfl le_rfl

end MathlibExt.GraphTheory.OddCycleLengths
