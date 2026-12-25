/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Nat.Log
public import MathlibExt.GraphTheory.OddCycleLengthsErdosProblem57.Expansion
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Linarith
import MathlibExt.Combinatorics.SimpleGraph.DegeneracyColoring

/-!
# Minimal almost dense sets of vertices

A finite set of vertices whose induced graph needs many colours has a subset with many edges of a
subgraph with a parity colouring (`exists_dense_bipartite_subgraph`). A minimal almost dense set
(`MinimalAlmostDense`) has large degrees (`MinimalAlmostDense.le_four_mul_ncard_neighbors`). If the
set is large, then after the deletion of few of its vertices the rest contains more than half of
them in a set whose subsets of at most half as many vertices as the whole set have a large boundary,
with at least `20 * √|X|` vertices for every such subset `X` that is not small
(`MinimalAlmostDense.exists_expanding_subset`). If the density parameter of a minimal almost dense
set exceeds `4 * (k + 5)` and the set has no complete bipartite subgraph with `k` vertices on each
side, then after the deletion of a set of `a` vertices, where `10 * (a + a ^ k * k)` is less than
the number of all vertices, some nonempty set remains in which every vertex has at least two
neighbours (`MinimalAlmostDense.exists_two_core_sdiff`).

Here `|s|` stands for `s.ncard`, which is 0 for an infinite set.
-/

@[expose] public section

open Finset SimpleGraph SimpleGraph.Walk

namespace MathlibExt.GraphTheory.OddCycleLengths

variable {V : Type*} {G : SimpleGraph V} {k m n M : ℕ} {s t : Set V} {x : V} {A B W : Set V}

/-! ### Ordered pairs of adjacent vertices -/

/-- The set of ordered pairs of adjacent vertices of $s$; every edge inside $s$ gives two pairs. -/
def adjPairs (G : SimpleGraph V) (s : Set V) : Set (V × V) :=
  {e | e.1 ∈ s ∧ e.2 ∈ s ∧ G.Adj e.1 e.2}

/-- A finite set has finitely many ordered pairs of adjacent vertices. -/
private lemma finite_adjPairs (G : SimpleGraph V) (hs : s.Finite) : (adjPairs G s).Finite :=
  (hs.prod hs).subset fun _ h ↦ ⟨h.1, h.2.1⟩

/-- Adding a vertex $x \notin s$ to a finite set $s$ adds two ordered pairs of adjacent vertices for
each neighbour of $x$ in $s$. -/
private lemma ncard_adjPairs_insert (G : SimpleGraph V) (hs : s.Finite) (hx : x ∉ s) :
    (adjPairs G (insert x s)).ncard = (adjPairs G s).ncard + 2 * (s ∩ G.neighborSet x).ncard := by
  let A := s ∩ G.neighborSet x
  have hA := hs.inter_of_left (G.neighborSet x)
  have h1 : adjPairs G (insert x s) = adjPairs G s ∪ (({x} : Set V) ×ˢ A ∪ A ×ˢ {x}) := by
    ext ⟨u, v⟩
    simp only [adjPairs, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_union, Set.mem_prod,
      Set.mem_singleton_iff, A, Set.mem_inter_iff, mem_neighborSet]
    have : ¬ G.Adj x x := G.loopless.irrefl _
    have := @SimpleGraph.Adj.symm V G
    grind
  have hd : Disjoint (({x} : Set V) ×ˢ A) (A ×ˢ {x}) := by
    refine Set.disjoint_left.mpr fun ⟨u, v⟩ h h' ↦ ?_
    exact hx ((show u = x from h.1) ▸ (show u ∈ s from h'.1.1))
  have hd' : Disjoint (adjPairs G s) (({x} : Set V) ×ˢ A ∪ A ×ˢ {x}) := by
    refine Set.disjoint_left.mpr ?_
    rintro ⟨u, v⟩ ⟨hu, hv, _⟩ (h | h)
    · exact hx ((show u = x from h.1) ▸ hu)
    · exact hx ((show v = x from h.2) ▸ hv)
  have f₁ := (Set.finite_singleton x).prod hA
  have f₂ := hA.prod (Set.finite_singleton x)
  rw [h1, Set.ncard_union_eq hd' (finite_adjPairs G hs) (f₁.union f₂), Set.ncard_union_eq hd f₁ f₂]
  simp [Set.ncard_prod, A, two_mul]

/-- If every vertex of a finite set $s$ has at least $n$ neighbours in $s$, then $s$ has at least
$n|s|$ ordered pairs of adjacent vertices. -/
private lemma mul_ncard_le_ncard_adjPairs (G : SimpleGraph V) (hs : s.Finite)
    (h : ∀ x ∈ s, n ≤ (s ∩ G.neighborSet x).ncard) : n * s.ncard ≤ (adjPairs G s).ncard := by
  classical
  have := hs.fintype
  have eq : adjPairs G s = ⋃ x : s, ({x.val} : Set V) ×ˢ (s ∩ G.neighborSet x.val) := by
    ext ⟨u, v⟩
    constructor
    · rintro ⟨hu, hv, e⟩; exact Set.mem_iUnion.mpr ⟨⟨u, hu⟩, rfl, hv, e⟩
    · intro hv
      obtain ⟨⟨x, hx⟩, h', hh⟩ := Set.mem_iUnion.mp hv
      have : u = x := h'; subst u; exact ⟨hx, hh⟩
  rw [eq, Set.ncard_iUnion_of_finite (fun x ↦ (Set.finite_singleton _).prod (hs.inter_of_left _)),
    finsum_eq_sum_of_fintype]
  · simp only [Set.ncard_prod, Set.ncard_singleton, one_mul]
    exact (show n * s.ncard = ∑ _x : s, n by simp [← Set.fintypeCard_eq_ncard, mul_comm]).le.trans
      (sum_le_sum fun x _ ↦ h _ x.property)
  · intro x y hne
    exact Set.disjoint_left.mpr fun _ hx hy ↦ hne (Subtype.ext
      ((Set.mem_singleton_iff.mp hx.1).symm.trans (Set.mem_singleton_iff.mp hy.1)))

/-- If a finite set $s$ has no nonempty subset in which every vertex has at least two neighbours,
then it has at most $2|s|$ ordered pairs of adjacent vertices. -/
private lemma ncard_adjPairs_le_of_no_core (hs : s.Finite)
    (h : ¬ ∃ Y ⊆ s, Y.Nonempty ∧ ∀ y ∈ Y, ∃ a ∈ Y, ∃ b ∈ Y, a ≠ b ∧ G.Adj y a ∧ G.Adj y b) :
    (adjPairs G s).ncard ≤ 2 * s.ncard := by
  classical
  induction s using WellFounded.induction (measure (fun s : Set V ↦ s.ncard)).wf with
  | h s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp [adjPairs]
    have hl : ∃ x ∈ s, (s ∩ G.neighborSet x).Subsingleton := by
      by_contra! he
      refine h ⟨s, Set.Subset.refl _, hne, fun x hx ↦ ?_⟩
      have hn : (s ∩ G.neighborSet x).Nontrivial := by
        simpa [Set.not_subsingleton_iff] using he x hx
      obtain ⟨a, ha, b, hb, hn⟩ := hn
      exact ⟨a, ha.1, b, hb.1, hn, ha.2, hb.2⟩
    obtain ⟨x, hx, hl⟩ := hl
    have ht : s \ {x} ⊂ s := ⟨Set.sdiff_subset, fun e ↦ (e hx).2 rfl⟩
    have e := Set.ncard_lt_ncard ht hs
    have hi := ih _ e hs.sdiff (by rintro ⟨Y, hY, hn, H⟩; exact h ⟨Y, hY.trans ht.1, hn, H⟩)
    have := ((hs.sdiff (t := {x})).inter_of_left (G.neighborSet x)).to_subtype
    have h1 : ((s \ {x}) ∩ G.neighborSet x).ncard ≤ 1 :=
      Set.ncard_le_one_iff_subsingleton.mpr
        (hl.anti (fun y hy ↦ ⟨hy.1.1, hy.2⟩))
    have eq := ncard_adjPairs_insert G hs.sdiff (show x ∉ s \ {x} from fun h ↦ h.2 rfl)
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx] at eq
    omega

/-! ### Dense subgraphs with a parity colouring -/

/-- The graph of the edges $xy$ of $G$ for which $c(x) + c(y)$ is odd. -/
private def parityCut (G : SimpleGraph V) (c : V → ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (c x + c y) % 2 = 1
  symm := ⟨fun x y h ↦ ⟨h.1.symm, by rw [add_comm]; exact h.2⟩⟩
  loopless := ⟨fun x h ↦ h.1.ne rfl⟩

/-- For every finite set $s$ there is a function $c$ such that at least half of the ordered pairs of
adjacent vertices of $s$ are adjacent in the graph of the edges $xy$ with $c(x) + c(y)$ odd. -/
private lemma exists_parityCut (G : SimpleGraph V) (hs : s.Finite) :
    ∃ c : V → ℕ, (adjPairs G s).ncard ≤ 2 * (adjPairs (parityCut G c) s).ncard := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp [adjPairs]⟩
  | @insert x s hx hs ih =>
    obtain ⟨c, hc⟩ := ih
    let f (i : ℕ) (z : V) := if z = x then i else c z
    have he (i : ℕ) : adjPairs (parityCut G (f i)) s = adjPairs (parityCut G c) s := by
      ext ⟨u, v⟩
      simp only [adjPairs, Set.mem_ofPred_eq, parityCut, f]
      split_ifs <;> grind
    have hsub : s ∩ G.neighborSet x ⊆ s ∩ (parityCut G (f 0)).neighborSet x ∪ s ∩
      (parityCut G (f 1)).neighborSet x := by
      rintro v ⟨hv, (e : G.Adj x v)⟩
      have hne : v ≠ x := e.ne.symm
      simp [hv, parityCut, f, hne, e]; omega
    have hh := (Set.ncard_le_ncard hsub ((hs.inter_of_left _).union (hs.inter_of_left _))).trans
      (Set.ncard_union_le _ _)
    rw [ncard_adjPairs_insert G hs hx]
    by_cases h : (s ∩ (parityCut G (f 1)).neighborSet x).ncard ≤
      (s ∩ (parityCut G (f 0)).neighborSet x).ncard
    · refine ⟨f 0, ?_⟩; rw [ncard_adjPairs_insert _ hs hx, he]; omega
    · refine ⟨f 1, ?_⟩; rw [ncard_adjPairs_insert _ hs hx, he]; omega

/-- If $n > 0$ and the graph induced on the finite set $s$ is not $2n$-colourable, then some
subgraph $H$ of $G$ with a parity colouring has at least $n|t|$ ordered pairs of adjacent vertices
in some nonempty $t \subseteq s$. -/
lemma exists_dense_bipartite_subgraph (G : SimpleGraph V) (hs : s.Finite) (hn : 0 < n)
    (h : ¬ (G.induce s).Colorable (2 * n)) :
    ∃ H ≤ G, ∃ f, ∃ t ⊆ s, IsParityColoring H f ∧ t.Nonempty ∧
      n * t.ncard ≤ (adjPairs H t).ncard := by
  have : Finite s := hs
  have bad : ¬ (G.induce s).IsDegenerate (2 * n - 1) := fun hd ↦ h (by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ 2 * n)] using hd.colorable)
  unfold IsDegenerate IsDegenerateOn at bad
  push Not at bad
  obtain ⟨T, ⟨x, hx⟩, -, hdeg⟩ := bad
  let t : Set V := Subtype.val '' T
  have ht : t ⊆ s := by rintro _ ⟨y, -, rfl⟩; exact y.property
  have hdeg' : ∀ y ∈ t, 2 * n ≤ (t ∩ G.neighborSet y).ncard := by
    rintro _ ⟨y, hy, rfl⟩
    have eq : t ∩ G.neighborSet y.val = Subtype.val '' ((G.induce s).neighborSet y ∩ T) := by
      ext z
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, e⟩; exact ⟨z, ⟨e, hz⟩, rfl⟩
      · rintro ⟨z, ⟨e, hz⟩, rfl⟩; exact ⟨⟨z, hz, rfl⟩, e⟩
    rw [eq, Set.ncard_image_of_injective _ Subtype.val_injective]
    have := hdeg y hy; omega
  have he := mul_ncard_le_ncard_adjPairs _ (hs.subset ht) hdeg'
  obtain ⟨c, hc⟩ := exists_parityCut G (hs.subset ht)
  exact ⟨parityCut G c, fun _ _ h ↦ h.1, c, t, ht, fun _ _ h ↦ h.2, ⟨x, x, hx, rfl⟩,
    by rw [mul_assoc] at he; omega⟩

/-! ### A logarithmic scale -/

/-- The number $4 + \lfloor \log_2 a^2 \rfloor$, which is 4 for $a = 0$. -/
def logScale (a : ℕ) : ℕ := 4 + Nat.log 2 (a ^ 2)

/-- The function `logScale` is nondecreasing. -/
lemma logScale_mono : Monotone logScale := fun _ _ h ↦ Nat.add_le_add_left
  (Nat.log_mono_right (Nat.pow_le_pow_left h _)) _

/-- If $a > 0$ and $3a \le 2b$, then `logScale a < logScale b`. -/
lemma logScale_lt {a b : ℕ} (ha : 0 < a) (h : 3 * a ≤ 2 * b) : logScale a < logScale b := by
  have hl : 2 * a ^ 2 ≤ b ^ 2 := by nlinarith
  have ht := Nat.pow_log_le_self 2 (show a ^ 2 ≠ 0 by positivity)
  have hp : 2 ^ (Nat.log 2 (a ^ 2) + 1) ≤ b ^ 2 := by rw [pow_succ]; nlinarith
  have := Nat.le_log_of_pow_le (by decide : 1 < 2) hp
  unfold logScale; omega

/-- The values of `logScale` are at least 2. -/
lemma two_le_logScale (x : ℕ) : 2 ≤ logScale x := by unfold logScale; omega

/-! ### Minimal almost dense sets -/

/-- With $\ell$ the value of `logScale` at $|s|$, the set $s$ has at least $d\,|s|\,(1 - 1/\ell)$
ordered pairs of adjacent vertices. -/
def AlmostDense (G : SimpleGraph V) (s : Set V) (d : ℕ) : Prop :=
  d * s.ncard * (logScale s.ncard - 1) ≤ (adjPairs G s).ncard * logScale s.ncard

/-- The finite nonempty set $s$ is almost dense with parameter $d > 0$, and no nonempty proper
subset of $s$ is. -/
structure MinimalAlmostDense (G : SimpleGraph V) (s : Set V) (d : ℕ) : Prop where
  /-- The set is finite. -/
  finite : s.Finite
  /-- The set is nonempty. -/
  nonempty : s.Nonempty
  /-- The density parameter is positive. -/
  pos : 0 < d
  /-- The set is almost dense. -/
  almostDense : AlmostDense G s d
  /-- No nonempty proper subset is almost dense. -/
  minimal : ∀ t ⊂ s, t.Nonempty → ¬ AlmostDense G t d

/-- A finite nonempty almost dense set, with parameter $n > 0$, contains a minimal almost dense set
with the same parameter. -/
lemma AlmostDense.exists_minimal (hs : s.Finite) (hne : s.Nonempty) (h : AlmostDense G s n)
    (hn : 0 < n) : ∃ t ⊆ s, MinimalAlmostDense G t n := by
  let K := {t : Set V | t ⊆ s ∧ t.Nonempty ∧ AlmostDense G t n}
  have fin : K.Finite := hs.finite_subsets.subset fun _ h ↦ h.1
  obtain ⟨t, ⟨ht, htn, hd⟩, hmin⟩ := fin.exists_minimalFor id K ⟨s, Set.Subset.refl _, hne, h⟩
  exact ⟨t, ht, hs.subset ht, htn, hn, hd, fun u hu hne h ↦ hu.2 (hmin
    (show u ∈ K from ⟨hu.1.trans ht, hne, h⟩) hu.1)⟩

/-- If $0 < c \le d$ and $ac \le b(c - 1)$, then $ad \le b(d - 1)$. -/
private lemma mul_le_mul_pred_of_le {a b c d : ℕ} (hc : 0 < c) (hle : c ≤ d)
    (h : a * c ≤ b * (c - 1)) : a * d ≤ b * (d - 1) := by
  apply Nat.le_of_mul_le_mul_left _ hc
  have h1 := Nat.mul_le_mul_right d h
  have h2 : b * (c - 1) * d ≤ b * (d - 1) * c := by
    rw [mul_assoc, mul_assoc b]
    apply Nat.mul_le_mul_left
    rw [Nat.sub_mul, Nat.sub_mul, one_mul, one_mul, mul_comm d c]; omega
  nlinarith

/-- If $0 < c \le d$ and $b(d - 1) \le ad$, then $b(c - 1) \le ac$. -/
private lemma mul_pred_le_mul_of_le {a b c d : ℕ} (hc : 0 < c) (hle : c ≤ d)
    (h : b * (d - 1) ≤ a * d) : b * (c - 1) ≤ a * c := by
  apply Nat.le_of_mul_le_mul_right _ (hc.trans_le hle)
  have h2 : b * (c - 1) * d ≤ b * (d - 1) * c := by
    rw [mul_assoc, mul_assoc b]
    apply Nat.mul_le_mul_left
    rw [Nat.sub_mul, Nat.sub_mul, one_mul, one_mul, mul_comm d c]; omega
  exact h2.trans (by simpa only [mul_right_comm a d c] using Nat.mul_le_mul_right c h)

/-- Let $s$ be minimal almost dense with parameter $n$ and $t$ a proper subset with `logScale` of
$|t|$ at most $m$. Then the number of ordered pairs of adjacent vertices of $t$ times $m$ is at most
$n|t|(m - 1)$. -/
private lemma MinimalAlmostDense.ncard_adjPairs_mul_le (h : MinimalAlmostDense G s n) (ht : t ⊂ s)
    (hr : logScale t.ncard ≤ m) : (adjPairs G t).ncard * m ≤ n * t.ncard * (m - 1) := by
  apply mul_le_mul_pred_of_le (by have := two_le_logScale t.ncard; omega) hr
  rcases t.eq_empty_or_nonempty with rfl | hne
  · simp [adjPairs]
  exact (lt_of_not_ge (h.minimal t ht hne)).le

/-- Let $s$ be minimal almost dense with parameter $n$, let $A, B \subseteq s$ be such that $B$
contains both ends of every edge from $A$ to $s$, and let $m$ be at least 1 and at most `logScale`
of $|s|$. Then $n|A|(m - 1)$ is at most $m$ times the number of ordered pairs of adjacent vertices
of $B$. -/
private lemma MinimalAlmostDense.mul_le_ncard_adjPairs (h : MinimalAlmostDense G s n) (ha : A ⊆ s)
    (hb : B ⊆ s) (hcov : ∀ a ∈ A, ∀ b ∈ s, G.Adj a b → a ∈ B ∧ b ∈ B) (hm : 1 ≤ m)
    (hr : m ≤ logScale s.ncard) : n * A.ncard * (m - 1) ≤ (adjPairs G B).ncard * m := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, hax⟩
  · simp
  have sub : adjPairs G s ⊆ adjPairs G (s \ A) ∪ adjPairs G B := by
    rintro ⟨x, y⟩ ⟨hx, hy, e⟩
    by_cases hv : x ∈ A
    · obtain ⟨h₁, h₂⟩ := hcov _ hv _ hy e; exact .inr ⟨h₁, h₂, e⟩
    by_cases hu : y ∈ A
    · obtain ⟨h₁, h₂⟩ := hcov _ hu _ hx e.symm; exact .inr ⟨h₂, h₁, e⟩
    exact .inl ⟨⟨hx, hv⟩, ⟨hy, hu⟩, e⟩
  have hsum := (Set.ncard_le_ncard sub ((finite_adjPairs G h.finite.sdiff).union
    (finite_adjPairs G (h.finite.subset hb)))).trans (Set.ncard_union_le _ _)
  have ht : s \ A ⊂ s := ⟨Set.sdiff_subset, fun hh ↦ (hh (ha hax)).2 hax⟩
  have hup := h.ncard_adjPairs_mul_le ht (logScale_mono (Set.ncard_le_ncard ht.1 h.finite))
  have den := h.almostDense
  unfold AlmostDense at den
  apply mul_pred_le_mul_of_le hm hr
  have hcard := Set.ncard_sdiff_add_ncard_of_subset ha h.finite
  have hsplit := congrArg (fun t ↦ n * t * (logScale s.ncard - 1)) hcard
  rw [mul_add, add_mul] at hsplit
  have := Nat.mul_le_mul_right (logScale s.ncard) hsum
  rw [add_mul] at this; omega

/-- A minimal almost dense set with parameter $n$ has at least $n/2$ vertices. -/
lemma MinimalAlmostDense.le_two_mul_ncard (h : MinimalAlmostDense G s n) : n ≤ 2 * s.ncard := by
  have hs := (Set.ncard_pos h.finite).mpr h.nonempty
  have hh : (adjPairs G s).ncard ≤ s.ncard * s.ncard := by
    rw [← Set.ncard_prod]
    exact Set.ncard_le_ncard (fun _ h ↦ ⟨h.1, h.2.1⟩) (h.finite.prod h.finite)
  have hd := mul_pred_le_mul_of_le (by decide : 0 < 2) (two_le_logScale s.ncard) h.almostDense
  simp only [Nat.reduceSub, mul_one] at hd
  apply Nat.le_of_mul_le_mul_right _ hs
  nlinarith

/-- Let $s$ be minimal almost dense, let $A, B \subseteq s$ be such that $B$ contains both ends of
every edge from $A$ to $s$, and let $m$ be at least `logScale` of $|B|$ and less than `logScale` of
$|s|$. Then $|A| \le m^2 (|B| - |A|)$, with the truncated difference of natural numbers. -/
lemma MinimalAlmostDense.ncard_le_of_cover (h : MinimalAlmostDense G s n) (ha : A ⊆ s) (hb : B ⊆ s)
    (hcov : ∀ a ∈ A, ∀ b ∈ s, G.Adj a b → a ∈ B ∧ b ∈ B) (hu : logScale B.ncard ≤ m)
    (hm : m < logScale s.ncard) : A.ncard ≤ (m * m) * (B.ncard - A.ncard) := by
  have hlt : B ⊂ s := ⟨hb, fun hh ↦ (not_lt.mpr (logScale_mono (Set.ncard_le_ncard hh
    (h.finite.subset hb)))) (hu.trans_lt hm)⟩
  have h1 := h.ncard_adjPairs_mul_le hlt hu
  have h2 := h.mul_le_ncard_adjPairs ha hb hcov (Nat.succ_pos m) hm
  change n * A.ncard * m ≤ (adjPairs G B).ncard * (m + 1) at h2
  have hp := two_le_logScale B.ncard
  have h3 := Nat.mul_le_mul_right (m + 1) h1
  have h4 := Nat.mul_le_mul_right m h2
  have eq : (m - 1) * (m + 1) + 1 = m * m := by
    rw [Nat.sub_mul, one_mul, mul_add, mul_one]
    have : 1 ≤ m * m := one_le_mul_of_one_le_of_one_le (by omega) (by omega); omega
  have h5 : A.ncard * (m * m) ≤ B.ncard * ((m - 1) * (m + 1)) := by
    apply Nat.le_of_mul_le_mul_left _ h.pos
    nlinarith only [h3, h4]
  have hh : A.ncard + (m * m) * A.ncard ≤ (m * m) * B.ncard := by
    have h6 : A.ncard ≤ B.ncard := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < m * m from Nat.mul_pos (by omega) (by omega))
      exact h5.trans (Nat.mul_le_mul_left _ (by omega))
    nlinarith only [h5, h6, congrArg (fun i ↦ B.ncard * i) eq]
  rw [Nat.mul_sub]; omega

/-- Every vertex of a minimal almost dense set $s$ with parameter $n$ has at least $n/4$ neighbours
in $s$. -/
lemma MinimalAlmostDense.le_four_mul_ncard_neighbors (h : MinimalAlmostDense G s n) (hx : x ∈ s) :
    n ≤ 4 * (s ∩ G.neighborSet x).ncard := by
  have sub : adjPairs G s ⊆ adjPairs G (s \ {x}) ∪
      (({x} : Set V) ×ˢ (s ∩ G.neighborSet x) ∪ (s ∩ G.neighborSet x) ×ˢ {x}) := by
    rintro ⟨a, b⟩ ⟨ha, hb, e⟩
    by_cases he : a = x
    · subst a; exact .inr (.inl ⟨rfl, hb, e⟩)
    by_cases he' : b = x
    · subst b; exact .inr (.inr ⟨⟨ha, e.symm⟩, rfl⟩)
    exact .inl ⟨⟨ha, he⟩, ⟨hb, he'⟩, e⟩
  have hh := h.finite.inter_of_left (G.neighborSet x)
  have h1 := (Set.ncard_le_ncard sub ((finite_adjPairs G h.finite.sdiff).union
    (((Set.finite_singleton _).prod hh).union (hh.prod (Set.finite_singleton _))))).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _))
  simp only [Set.ncard_prod, Set.ncard_singleton, one_mul, mul_one] at h1
  have ht : s \ {x} ⊂ s := ⟨Set.sdiff_subset, fun e ↦ (e hx).2 rfl⟩
  have hu := h.ncard_adjPairs_mul_le ht (logScale_mono (Set.ncard_le_ncard ht.1 h.finite))
  have he := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hx) h.finite
  rw [Set.ncard_singleton] at he
  have hd := h.almostDense
  unfold AlmostDense at hd
  nth_rw 1 [← he] at hd
  rw [mul_add, mul_one, add_mul] at hd
  have := Nat.mul_le_mul_right (logScale s.ncard) h1
  rw [add_mul] at this
  have h2 : n * (logScale s.ncard - 1) ≤ ((s ∩ G.neighborSet x).ncard +
    (s ∩ G.neighborSet x).ncard) * logScale s.ncard := by omega
  have := mul_pred_le_mul_of_le (by decide : 0 < 2) (two_le_logScale _) h2
  simp at this; omega

/-! ### Expansion of minimal almost dense sets -/

/-- Let $s$ be minimal almost dense and $A \subseteq s$ with $2|A| \le |s|$. If $m$ is at least
`logScale` of $2|A|$, then $|A| \le m^2 |\partial A|$, where $\partial A$ is the set of vertices of
$s \setminus A$ with a neighbour in $A$. -/
private lemma MinimalAlmostDense.ncard_le_boundary (h : MinimalAlmostDense G s n) (ha : A ⊆ s)
    (hb : 2 * A.ncard ≤ s.ncard) (hm : logScale (2 * A.ncard) ≤ m) :
    A.ncard ≤ (m * m) * (s ∩ G.externalNeighborSet A).ncard := by
  let U := A ∪ s ∩ G.externalNeighborSet A
  have hU : U ⊆ s := Set.union_subset ha Set.inter_subset_left
  have hcard : U.ncard ≤ A.ncard + (s ∩ G.externalNeighborSet A).ncard := Set.ncard_union_le _ _
  by_cases e : A.ncard ≤ 6 * (s ∩ G.externalNeighborSet A).ncard
  · exact e.trans (Nat.mul_le_mul_right _ (by unfold logScale at hm; nlinarith))
  have hpos : 0 < U.ncard := by
    have := Set.ncard_le_ncard (show A ⊆ U from Set.subset_union_left) (h.finite.subset hU)
    omega
  have hlev := logScale_lt (b := s.ncard) hpos (by omega)
  have hsmall : logScale U.ncard ≤ m :=
    (logScale_mono (by omega : U.ncard ≤ 2 * A.ncard)).trans hm
  have hg := h.ncard_le_of_cover ha hU (fun x hx y hy e ↦ ⟨.inl hx, by
    by_cases h' : y ∈ A
    · exact .inl h'
    exact .inr ⟨hy, h', x, hx, e⟩⟩) le_rfl hlev
  exact hg.trans (Nat.mul_le_mul (Nat.mul_le_mul hsmall hsmall) (by omega))

/-- Deleting a finite set $W$ from a finite set $s$ removes at most $|W|$ vertices from the set of
vertices of $s$ outside $A$ with a neighbour in $A$. -/
private lemma ncard_boundary_le_add (G : SimpleGraph V) (s W A : Set V) (hs : s.Finite)
    (hw : W.Finite) :
    (s ∩ G.externalNeighborSet A).ncard ≤ ((s \ W) ∩ G.externalNeighborSet A).ncard + W.ncard := by
  have sub : s ∩ G.externalNeighborSet A ⊆ (s \ W) ∩ G.externalNeighborSet A ∪ W := by
    rintro x ⟨hx, hn, ha⟩
    by_cases e : x ∈ W
    · exact .inr e
    exact .inl ⟨⟨hx, e⟩, hn, ha⟩
  exact (Set.ncard_le_ncard sub ((hs.sdiff.subset Set.inter_subset_left).union hw)).trans
    (Set.ncard_union_le _ _)

/-- Let $s$ be minimal almost dense, $W \subseteq s$ with $|W| \le M$, $a$ the value of `logScale`
at $|s|$ and $q$ its value at $2t$, and let $2t \le |s|$ with $t$ at least $8a^2(2a^2M + M + 1)$ and
$3200a^4$. Then $s \setminus W$ has a subset $C$ with more than half of the vertices of $s$ and $|s
\setminus C| \le t$ such that $|X| \le 2a^2 |\partial X|$ for all $X \subseteq C$ with $2|X| \le
|s|$, and such that those with $|\partial X|^2 < 400|X|$ have fewer than $1600q^4$ vertices. Here
$\partial X$ is the set of vertices of $C \setminus X$ with a neighbour in $X$. -/
lemma MinimalAlmostDense.exists_expanding_subset (h : MinimalAlmostDense G s n) (hW : W ⊆ s)
    (hw : W.ncard ≤ M) (a q t : ℕ) (ha : a = logScale s.ncard) (hq : q = logScale (2 * t))
    (ht : 8 * a ^ 2 * (2 * a ^ 2 * M + M + 1) ≤ t) (ht' : 3200 * a ^ 4 ≤ t) (hb : 2 * t ≤ s.ncard) :
    ∃ C ⊆ s \ W, s.ncard < 2 * C.ncard ∧ (s \ C).ncard ≤ t ∧
      BoundaryExpands G C s.ncard (2 * a ^ 2) ∧
      ∀ X ⊆ C, 2 * X.ncard ≤ s.ncard →
        (C ∩ G.externalNeighborSet X).ncard ^ 2 < 400 * X.ncard → X.ncard < 1600 * q ^ 4 := by
  classical
  have aa : 2 ≤ a := ha ▸ two_le_logScale _
  have qa : q ≤ a := by rw [ha, hq]; exact logScale_mono hb
  have qq : 2 ≤ q := hq ▸ two_le_logScale _
  have at' : 8 * (2 * a ^ 2 * M + M + 1) ≤ t := by
    exact le_trans (Nat.mul_le_mul_right _ (show 8 ≤ 8 * a ^ 2 by nlinarith)) ht
  let B := {U : Set V | U ⊆ s \ W ∧ U.ncard ≤ t ∧
    2 * q ^ 2 * ((s \ W) ∩ G.externalNeighborSet U).ncard ≤ U.ncard}
  have hb' : B.Finite := (h.finite.sdiff (t := W)).finite_subsets.subset (fun _ h ↦ h.1)
  have he : B.Nonempty := ⟨∅, by simp [B, externalNeighborSet]⟩
  obtain ⟨U, ⟨hU, hu, hu'⟩, hmax⟩ := hb'.exists_maximalFor id B he
  have us := hU.trans Set.sdiff_subset
  have uf := h.finite.subset us
  have hub : U.ncard ≤ 2 * a ^ 2 * M := by
    have hi := h.ncard_le_boundary us (by omega) (m := q) ((logScale_mono
      (by omega : 2 * U.ncard ≤ 2 * t)).trans_eq hq.symm)
    have hj := Nat.mul_le_mul_left (q ^ 2) (ncard_boundary_le_add G s W U h.finite
      (h.finite.subset hW))
    have hk := Nat.mul_le_mul (Nat.pow_le_pow_left qa 2) hw
    rw [mul_add] at hj
    rw [sq] at hu' hj hk
    rw [mul_assoc] at hu' ⊢
    omega
  let C := (s \ W) \ U
  have cs : C ⊆ s := Set.sdiff_subset.trans Set.sdiff_subset
  have cf := h.finite.subset cs
  have out : (s \ C).ncard ≤ M + 2 * a ^ 2 * M := by
    have hsub : s \ C ⊆ W ∪ U := by
      intro z hz
      by_cases zw : z ∈ W
      · exact .inl zw
      exact .inr (by by_contra zu; exact hz.2 ⟨⟨hz.1, zw⟩, zu⟩)
    exact (Set.ncard_le_ncard hsub ((h.finite.subset hW).union uf)).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add hw hub))
  have first (X : Set V) (hx : X ⊆ C) (hxt : 2 * X.ncard ≤ t) :
      X.ncard ≤ 2 * q ^ 2 * (C ∩ G.externalNeighborSet X).ncard := by
    by_contra! bad
    have hsub : (s \ W) ∩ G.externalNeighborSet (U ∪ X) ⊆
      (s \ W) ∩ G.externalNeighborSet U ∪ C ∩ G.externalNeighborSet X := by
      rintro z ⟨hz, hz', y, (hy | hy), e⟩
      · exact .inl ⟨hz, fun he ↦ hz' (.inl he), y, hy, e⟩
      · exact .inr ⟨⟨hz, fun he ↦ hz' (.inl he)⟩, fun he ↦ hz' (.inr he), y, hy, e⟩
    have hd : Disjoint U X := Set.disjoint_left.mpr fun _ hu hx' ↦ (hx hx').2 hu
    have xfin := cf.subset hx
    have eq := Set.ncard_union_eq hd uf xfin
    have hfr := (Set.ncard_le_ncard hsub ((h.finite.sdiff.subset Set.inter_subset_left).union
      (cf.subset Set.inter_subset_left))).trans (Set.ncard_union_le _ _)
    have hmem : U ∪ X ∈ B := by
      refine ⟨Set.union_subset hU (hx.trans Set.sdiff_subset), by omega, ?_⟩
      apply (Nat.mul_le_mul_left (2 * q ^ 2) hfr).trans
      rw [mul_add]; omega
    have hi : X ⊆ U := Set.subset_union_right.trans (hmax hmem Set.subset_union_left)
    have zero : X = ∅ := Set.eq_empty_of_forall_notMem fun _ hz ↦ (hx hz).2 (hi hz)
    simp [zero] at bad
  have ex : BoundaryExpands G C s.ncard (2 * a ^ 2) := by
    intro X hx hx'
    by_cases hh : 2 * X.ncard ≤ t
    · exact (first X hx hh).trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left qa _)))
    have hi := h.ncard_le_boundary (hx.trans cs) hx' (m := a)
      ((logScale_mono hx').trans_eq ha.symm)
    have hh' := ncard_boundary_le_add G s (s \ C) X h.finite h.finite.sdiff
    have eq : s \ (s \ C) = C := by ext; simp; grind
    rw [eq] at hh'
    have h2 := Nat.mul_le_mul_left (a * a) hh'
    have h3 := Nat.mul_le_mul_left (a * a) out
    rw [mul_add] at h2
    rw [sq a, mul_assoc 8, mul_add, mul_add, mul_add (a * a)] at ht
    rw [sq a, mul_add] at h3
    rw [sq a, mul_assoc]
    omega
  have huv := Set.ncard_sdiff_add_ncard_of_subset cs h.finite
  refine ⟨C, Set.sdiff_subset, by omega, by omega, ex, ?_⟩
  intro X hx hx' he
  by_cases hxt : 2 * X.ncard ≤ t
  · have hh := Nat.pow_le_pow_left (first X hx hxt) 2
    have hpow : X.ncard ^ 2 < 1600 * q ^ 4 * X.ncard := by
      have hh' := Nat.mul_lt_mul_of_pos_left he (show 0 < (2 * q ^ 2) ^ 2 by positivity)
      nlinarith only [hh, hh']
    exact lt_of_mul_lt_mul_right (by rwa [← sq] : X.ncard * X.ncard < _) (Nat.zero_le _)
  have hh := Nat.pow_le_pow_left (ex _ hx hx') 2
  have hh' := Nat.mul_lt_mul_of_pos_left he (show 0 < (2 * a ^ 2) ^ 2 by positivity)
  have hm : X.ncard < 1600 * a ^ 4 := lt_of_mul_lt_mul_right
    (show X.ncard * X.ncard < 1600 * a ^ 4 * X.ncard by nlinarith only [hh, hh']) (Nat.zero_le _)
  omega

/-! ### Coverings and sets without a large biclique -/

/-- A set that is covered by the finite sets $f(i)$ for $i$ in a finite set $I$, each with at most
$n$ elements, has at most $n|I|$ elements. -/
lemma ncard_le_mul_of_cover {ι : Type*} {I : Set ι} (hi : I.Finite) (f : ι → Set V)
    (hf : ∀ i ∈ I, (f i).Finite) (hb : ∀ i ∈ I, (f i).ncard ≤ n) (h : ∀ x ∈ s, ∃ i ∈ I, x ∈ f i) :
    s.ncard ≤ I.ncard * n := by
  classical
  let := hi.fintype
  have sub : s ⊆ ⋃ i : I, f i.val := by
    intro x hx
    obtain ⟨i, hi, h⟩ := h x hx
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, h⟩
  calc
    _ ≤ _ := Set.ncard_le_ncard sub (Set.finite_iUnion fun i ↦ hf _ i.property)
    _ ≤ _ := Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _i : I, n := sum_le_sum fun i _ ↦ hb _ i.property
    _ = _ := by simp [← Set.fintypeCard_eq_ncard]

/-- There are no $A, B \subseteq s$ with $r$ vertices each such that every vertex of $A$ is adjacent
to every vertex of $B$; such a pair is called a *biclique* with $r$ vertices on each side. -/
def NoBiclique (G : SimpleGraph V) (s : Set V) (r : ℕ) : Prop :=
  ∀ A ⊆ s, ∀ B ⊆ s, A.ncard = r → B.ncard = r →
    ¬ G.IsCompleteBetween A B

/-- The set of vertices of $s$ with at least $r$ neighbours in $A$. -/
def highDegreeInto (G : SimpleGraph V) (s A : Set V) (r : ℕ) : Set V :=
  {x ∈ s | r ≤ (A ∩ G.neighborSet x).ncard}

/-- If the finite set $s$ has no biclique with $n$ vertices on each side, then at most $|A|^n n$
vertices of $s$ have at least $n$ neighbours in $A \subseteq s$. -/
lemma NoBiclique.ncard_highDegreeInto_le (h : NoBiclique G s n) (hs : s.Finite) (ha : A ⊆ s) :
    (highDegreeInto G s A n).ncard ≤ A.ncard ^ n * n := by
  let F := fun B : Set V ↦ {x ∈ s | ∀ y ∈ B, G.Adj x y}
  let I := {B ⊆ A | B.ncard = n}
  have hA := hs.subset ha
  have hI : I.Finite := hA.finite_subsets.subset fun _ h ↦ h.1
  have hf : ∀ B ∈ I, (F B).ncard ≤ n := by
    intro B hb
    by_contra! hlt
    obtain ⟨U, hu, _, he⟩ := Set.exists_subset_ncard_eq hlt.le
    exact h U (fun _ h ↦ (hu h).1) B (hb.1.trans ha) he hb.2 (fun _ h _ hy ↦ (hu h).2 _ hy)
  have hh := ncard_le_mul_of_cover (s := highDegreeInto G s A n) hI F
    (fun _ _ ↦ hs.subset fun _ h ↦ h.1) hf (by
      intro x hx
      obtain ⟨B, hb, _, he⟩ := Set.exists_subset_ncard_eq hx.2
      exact ⟨B, ⟨fun _ h ↦ (hb h).1, he⟩, hx.1, fun _ h ↦ (hb h).2⟩)
  exact hh.trans (Nat.mul_le_mul_right _ ((Set.ncard_powerset_ncard hA n).le.trans
    (Nat.choose_le_pow _ _)))

/-- Let $s$ be minimal almost dense with parameter $n > 4(k + 5)$ and without a biclique with $k$
vertices on each side, and $A \subseteq s$ with $10(|A| + |A|^k k) < |s|$. Then $s \setminus A$ has
a nonempty subset in which every vertex has at least two neighbours. -/
lemma MinimalAlmostDense.exists_two_core_sdiff (h : MinimalAlmostDense G s n)
    (box : NoBiclique G s k) (ha : A ⊆ s) (hk : 4 * (k + 5) < n)
    (hn : 10 * (A.ncard + A.ncard ^ k * k) < s.ncard) :
    ∃ Y ⊆ s \ A, Y.Nonempty ∧ ∀ y ∈ Y, ∃ a ∈ Y, ∃ b ∈ Y, a ≠ b ∧ G.Adj y a ∧ G.Adj y b := by
  classical
  by_contra he
  have low := ncard_adjPairs_le_of_no_core h.finite.sdiff he
  let T := (s \ A) \ highDegreeInto G s A k
  have tf : T.Finite := h.finite.sdiff.sdiff
  have big : 2 * (s \ A).ncard < 3 * T.ncard := by
    have h₁ := Set.ncard_sdiff_add_ncard_of_subset ha h.finite
    have h₂ := box.ncard_highDegreeInto_le h.finite ha
    have h₃ : (s \ A).ncard ≤ T.ncard + (highDegreeInto G s A k).ncard := by
      have hs : s \ A ⊆ T ∪ highDegreeInto G s A k := by
        intro x hx
        by_cases e : x ∈ highDegreeInto G s A k
        · exact .inr e
        exact .inl ⟨hx, e⟩
      exact (Set.ncard_le_ncard hs (tf.union (h.finite.subset fun _ h ↦ h.1))).trans
        (Set.ncard_union_le _ _)
    omega
  have deg (x : V) (hx : x ∈ T) : 3 ≤ ((s \ A) ∩ G.neighborSet x).ncard := by
    have h₁ := h.le_four_mul_ncard_neighbors hx.1.1
    have h₂ : (A ∩ G.neighborSet x).ncard < k := lt_of_not_ge fun he ↦ hx.2 ⟨hx.1.1, he⟩
    have sub : s ∩ G.neighborSet x ⊆ (s \ A) ∩ G.neighborSet x ∪ A ∩ G.neighborSet x := by
      rintro z ⟨hz, e⟩
      by_cases he : z ∈ A
      · exact .inr ⟨he, e⟩
      exact .inl ⟨⟨hz, he⟩, e⟩
    have := (Set.ncard_le_ncard sub ((h.finite.sdiff.inter_of_left _).union
      ((h.finite.subset ha).inter_of_left _))).trans
      (Set.ncard_union_le _ _)
    omega
  let := tf.fintype
  let F := fun x : T ↦ ({x.val} : Set V) ×ˢ ((s \ A) ∩ G.neighborSet x.val)
  have fd : Pairwise (fun i j ↦ Disjoint (F i) (F j)) := by
    intro x y hne
    exact Set.disjoint_left.mpr fun _ hx hy ↦ hne (Subtype.ext
      ((Set.mem_singleton_iff.mp hx.1).symm.trans (Set.mem_singleton_iff.mp hy.1)))
  have sub : (⋃ x, F x) ⊆ adjPairs G (s \ A) := by
    intro e he
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp he
    have eq : e.1 = x.val := hx.1
    exact ⟨eq.symm ▸ x.property.1, hx.2.1, eq.symm ▸ hx.2.2⟩
  have hh : 3 * T.ncard ≤ (⋃ x, F x).ncard := by
    rw [Set.ncard_iUnion_of_finite (fun x ↦ (Set.finite_singleton _).prod
      (h.finite.sdiff.inter_of_left _)) fd,
      finsum_eq_sum_of_fintype]
    exact (show 3 * T.ncard = ∑ _x : T, 3 by simp [← Set.fintypeCard_eq_ncard, mul_comm]).le.trans
      (sum_le_sum fun x _ ↦ by simpa [F, Set.ncard_prod] using deg _ x.property)
  exact big.not_ge (hh.trans
    ((Set.ncard_le_ncard sub (finite_adjPairs _ h.finite.sdiff)).trans low))

end MathlibExt.GraphTheory.OddCycleLengths
