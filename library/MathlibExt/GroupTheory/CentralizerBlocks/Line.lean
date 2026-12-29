/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

/-!
# Directed axes on a tree

In a tree a walk with no immediate reversal is a path. Two such doubly infinite
walks shifted forward by the same isometry agree up to an index translation.
To see this, join corresponding points far in both directions. The two connectors
have bounded length, so they cannot account for any fixed point in the middle.
-/

namespace MathlibExt.GroupTheory.CentralizerBlocks

variable {V : Type*} {T : SimpleGraph V} {f : V → V}

/-- A doubly infinite walk without immediate reversals, taken forward a positive
number of steps by `f`. -/
public structure Line (T : SimpleGraph V) (f : V → V) where
  /-- The vertex at each integer index. -/
  v : ℤ → V
  /-- The shift in indices. -/
  k : ℤ
  /-- The shift is positive. -/
  pos : 0 < k
  /-- The map acts by the specified shift. -/
  period : ∀ i, f (v i) = v (i + k)
  /-- Successive vertices are adjacent. -/
  adj : ∀ i, T.Adj (v i) (v (i + 1))
  /-- No step immediately reverses the preceding step. -/
  straight : ∀ i, v (i - 1) ≠ v (i + 1)

namespace Line

/-- On a finite integer interval, adjacent steps without immediate reversals in a tree
give a path of length the difference of the endpoints. Its support consists of
the visited vertices, and on a nondegenerate interval its first edge joins the
first two vertices. -/
public theorem interval (ht : T.IsTree) (v : ℤ → V) (i j : ℤ) (hij : i ≤ j)
    (ha : ∀ l, i ≤ l → l < j → T.Adj (v l) (v (l + 1)))
    (hs : ∀ l, i < l → l < j → v (l - 1) ≠ v (l + 1)) :
    ∃ p : T.Walk (v i) (v j), p.IsPath ∧ (p.length : ℤ) = j - i ∧
      (∀ x, x ∈ p.support ↔ ∃ n, i ≤ n ∧ n ≤ j ∧ v n = x) ∧
      (i < j → p.edges.head? = some s(v i, v (i + 1))) := by
  induction h : (j - i).toNat generalizing i with
  | zero =>
    have : i = j := by omega
    subst i
    refine ⟨.nil, by simp, by simp, fun x ↦ ?_, by simp⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
    exact ⟨fun h ↦ ⟨j, le_rfl, le_rfl, h.symm⟩, fun ⟨m, h, k, e⟩ ↦ by
      rwa [le_antisymm k h, eq_comm] at e⟩
  | succ n ih =>
    have hlt : i < j := by omega
    obtain ⟨p, hp, hl, hm, he⟩ := ih (i + 1) (by omega)
      (fun l h ↦ ha l (by omega)) (fun l h ↦ hs l (by omega)) (by omega)
    refine ⟨.cons (ha i le_rfl hlt) p, ?_, ?_, ?_, ?_⟩
    · rw [ht.isAcyclic.isPath_iff_isChain, SimpleGraph.Walk.edges_cons, List.isChain_cons]
      refine ⟨?_, (ht.isAcyclic.isPath_iff_isChain p).mp hp⟩
      intro e hmem
      by_cases h' : i + 1 < j
      · rw [he h'] at hmem
        have he' : e = s(v (i + 1), v (i + 1 + 1)) := (Option.mem_some_iff.mp hmem).symm
        have hne := hs (i + 1) (by omega) h'
        rw [add_sub_cancel_right] at hne
        subst e
        simp [hne, (ha i le_rfl hlt).ne]
      · have hem : p.edges = [] := List.length_eq_zero_iff.mp (by
          rw [SimpleGraph.Walk.length_edges]; omega)
        simp [hem] at hmem
    · rw [SimpleGraph.Walk.length_cons]
      omega
    · intro x
      rw [SimpleGraph.Walk.support_cons, List.mem_cons, hm]
      constructor
      · rintro (rfl | ⟨m, hmi, hmj, hm⟩)
        · exact ⟨i, le_rfl, hij, rfl⟩
        · exact ⟨m, by omega, hmj, hm⟩
      · rintro ⟨m, hmi, hmj, rfl⟩
        rcases hmi.eq_or_lt with rfl | hmi
        · exact Or.inl rfl
        · exact Or.inr ⟨m, by omega, hmj, rfl⟩
    · simp

/-- In a tree, the distance on any nonbacktracking integer interval is its length. -/
public theorem interval_dist (ht : T.IsTree) (v : ℤ → V) (i j : ℤ) (hij : i ≤ j)
    (ha : ∀ l, i ≤ l → l < j → T.Adj (v l) (v (l + 1)))
    (hs : ∀ l, i < l → l < j → v (l - 1) ≠ v (l + 1)) :
    (T.dist (v i) (v j) : ℤ) = j - i := by
  obtain ⟨p, hp, hl, _⟩ := interval ht v i j hij ha hs
  obtain ⟨q, hq⟩ := ht.connected.exists_walk_length_eq_dist (v i) (v j)
  have he := (ht.existsUnique_path _ _).unique hp (q.isPath_of_length_eq_dist hq)
  rwa [← hq, ← he]

/-- On a tree the line is an isometric embedding of the integer indices. -/
public theorem iso (u : Line T f) (ht : T.IsTree) (i j : ℤ) :
    (T.dist (u.v i) (u.v j) : ℤ) = |i - j| := by
  have h (a b : ℤ) (hab : a ≤ b) := interval_dist ht u.v a b hab
    (fun l _ _ ↦ u.adj l) (fun l _ _ ↦ u.straight l)
  rcases le_total i j with hij | hji
  · rw [h i j hij, abs_of_nonpos (by omega)]
    omega
  · rw [SimpleGraph.dist_comm, h j i hji, abs_of_nonneg (by omega)]

private lemma segment (u : Line T f) (ht : T.IsTree) (i j : ℤ) (hij : i ≤ j) :
    ∃ p : T.Walk (u.v i) (u.v j), p.IsPath ∧
      ∀ x, x ∈ p.support ↔ ∃ n, i ≤ n ∧ n ≤ j ∧ u.v n = x := by
  obtain ⟨p, hp, _, hm, _⟩ := interval ht u.v i j hij
    (fun l _ _ ↦ u.adj l) (fun l _ _ ↦ u.straight l)
  exact ⟨p, hp, hm⟩

private lemma from_left {a b x : V} (p : T.Walk a b) (h : x ∈ p.support) :
    T.dist a x ≤ p.length := by
  classical
  apply (SimpleGraph.dist_le (p.takeUntil x h)).trans
  have he := congrArg SimpleGraph.Walk.length (p.take_spec h)
  rw [SimpleGraph.Walk.length_append] at he
  omega

/-- A geodesic quadrilateral in a tree has no gap in its middle segment. -/
private theorem middle (ht : T.IsTree) {a b c d x : V}
    (p : T.Walk a b) (hp : p.IsPath) (hx : x ∈ p.support)
    (q : T.Walk c d) (hl : T.dist a c < T.dist a x)
    (hr : T.dist b d < T.dist b x) : x ∈ q.support := by
  classical
  obtain ⟨l,hl'⟩ := ht.connected.exists_walk_length_eq_dist a c
  obtain ⟨r,hr'⟩ := ht.connected.exists_walk_length_eq_dist b d
  let w := (l.append q).append r.reverse
  have he : (⟨p,hp⟩ : T.Path a b) = w.toPath := (ht.isAcyclic.subsingleton_path _ _).elim _ _
  have h : x ∈ w.support := by
    apply w.support_toPath_subset_support
    rw [← he]
    exact hx
  simp only [w,SimpleGraph.Walk.mem_support_append_iff,
    SimpleGraph.Walk.support_reverse, List.mem_reverse] at h
  rcases h with (h|h)|h
  · have := from_left l h
    omega
  · exact h
  · have := from_left r h
    omega

private lemma parallel (h : ∀ a b, T.dist (f a) (f b) = T.dist a b)
    (u w : Line T f) (i j n : ℤ) :
    T.dist (u.v (i+n*u.k)) (w.v (j+n*w.k)) = T.dist (u.v i) (w.v j) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_mul,one_mul,← add_assoc,add_mul,one_mul,← add_assoc,← u.period,← w.period,h,ih]
  | pred n ih =>
    rw [← h, u.period, w.period]
    convert ih using 2 <;> congr 1 <;> ring

private theorem contains (ht : T.IsTree) (h : ∀ a b, T.dist (f a) (f b) = T.dist a b)
    (u w : Line T f) (i : ℤ) : ∃ j, w.v j = u.v i := by
  let n : ℤ := T.dist (u.v i) (w.v i) + (1:ℤ)
  have hn : 0 < n := by unfold n; omega
  have hu : n ≤ n*u.k := by nlinarith [u.pos]
  have hw : 0 < n*w.k := mul_pos hn w.pos
  obtain ⟨p,hp,pm⟩ := u.segment ht (i+(-n)*u.k) (i+n*u.k) (by rw [neg_mul]; omega)
  obtain ⟨q,_,qm⟩ := w.segment ht (i+(-n)*w.k) (i+n*w.k) (by rw [neg_mul]; omega)
  have hix : u.v i ∈ p.support := (pm _).mpr ⟨i,by rw [neg_mul];omega,by omega,rfl⟩
  have hq : u.v i ∈ q.support := by
    apply middle ht p hp hix q
    · rw [parallel h u w i i (-n)]
      have h1 := u.iso ht (i+(-n)*u.k) i
      rw [neg_mul, abs_of_nonpos (by omega)] at h1
      rw [neg_mul]
      dsimp [n] at *
      omega
    · rw [parallel h u w i i n]
      have h2 := u.iso ht (i+n*u.k) i
      rw [abs_of_nonneg (by omega)] at h2
      dsimp [n] at *
      omega
  obtain ⟨j,_,_,hj⟩ := (qm _).mp hq
  exact ⟨j,hj⟩

/-- Two lines on a tree shifted forward by the same distance-preserving map agree
up to translation of the indices, including their orientations. -/
public theorem align (ht : T.IsTree) (h : ∀ a b, T.dist (f a) (f b) = T.dist a b)
    (u w : Line T f) : ∃ j, ∀ i, u.v i = w.v (j+i) := by
  obtain ⟨j,hj⟩ := contains ht h u w 0
  have hj' := congrArg f hj
  rw [w.period,u.period,zero_add] at hj'
  have he := w.iso ht (j+w.k) j
  rw [hj',hj,u.iso ht,show j+w.k-j = w.k by omega,sub_zero,abs_of_pos w.pos,abs_of_pos u.pos] at he
  refine ⟨j,fun i => ?_⟩
  obtain ⟨l,hl⟩ := contains ht h u w i
  have h1 := w.iso ht l j
  have h2 := w.iso ht l (j+w.k)
  rw [hl,hj,u.iso ht,sub_zero] at h1
  rw [hl,hj',u.iso ht] at h2
  rcases abs_eq_abs.mp h1 with H|H <;> rcases abs_eq_abs.mp h2 with K|K
  all_goals have hm := u.pos; rw [show j+i=l by omega,hl]

variable {H : Type*} [Group H] [MulAction H V]

/-- Extend a vertex sequence by translating each copy of the half-open interval
from zero to `k` by the corresponding power of `g`. Used for positive `k`. -/
@[expose] public def tile (g : H) (k : ℤ) (v : ℤ → V) (i : ℤ) : V :=
  g ^ (i / k) • v (i % k)

/-- A shift by any whole number of periods in the repeated sequence acts by
the corresponding power, for positive period. -/
public theorem repeat_shift (g : H) {k : ℤ} (hk : 0 < k) (v : ℤ → V) (i n : ℤ) :
    tile g k v (i + n * k) = g ^ n • tile g k v i := by
  unfold tile
  rw [Int.add_mul_ediv_right _ _ hk.ne', Int.add_mul_emod_self_right, add_comm,
    zpow_add, mul_smul]

/-- Repetition of a segment with positive period whose endpoint is the translate
of its start agrees with it on the closed interval, including the right endpoint. -/
public theorem repeat_eq {g : H} {k : ℤ} (hk : 0 < k) {v : ℤ → V}
    (he : v k = g • v 0) {i : ℤ} (hi : 0 ≤ i) (hi' : i ≤ k) :
    tile g k v i = v i := by
  rcases hi'.eq_or_lt with rfl | hl
  · simp [tile, Int.ediv_self hk.ne', he]
  · simp [tile, Int.ediv_eq_zero_of_lt hi hl, Int.emod_eq_of_lt hi hl]

/-- Repeating a finite segment by an adjacency-preserving group action gives a
line shifted by `g` if its positive-length segment has adjacent steps, has no
immediate reversals, ends at the translate of its start, and does not reverse at
the junction with its next copy. -/
@[expose] public def ofPeriod (ha : ∀ (a : H) {x y : V}, T.Adj x y → T.Adj (a • x) (a • y))
    (g : H) (v : ℤ → V) (k : ℤ) (hk : 0 < k) (he : v k = g • v 0)
    (had : ∀ i, 0 ≤ i → i < k → T.Adj (v i) (v (i + 1)))
    (hs : ∀ i, 0 < i → i < k → v (i - 1) ≠ v (i + 1))
    (hj : v (k - 1) ≠ g • v 1) : Line T (g • ·) where
  v := tile g k v
  k := k
  pos := hk
  period i := by simpa using (repeat_shift g hk v i 1).symm
  adj i := by
    have h := Int.emod_add_ediv_mul i k
    generalize hr : i % k = r at h
    generalize hn : i / k = n at h
    have hr0 : 0 ≤ r := hr ▸ Int.emod_nonneg i hk.ne'
    have hrk : r < k := hr ▸ Int.emod_lt_of_pos i hk
    rw [show i + 1 = r + 1 + n * k by omega, ← h, repeat_shift _ hk, repeat_shift _ hk,
      repeat_eq hk he hr0 hrk.le, repeat_eq hk he (by omega) (by omega)]
    exact ha _ (had _ hr0 hrk)
  straight i := by
    obtain ⟨r, n, hr0, hrk, hi⟩ : ∃ r n : ℤ, 0 < r ∧ r ≤ k ∧ i = r + n * k := by
      refine ⟨(i - 1) % k + 1, (i - 1) / k, ?_, ?_, ?_⟩
      · have := Int.emod_nonneg (i - 1) hk.ne'; omega
      · have := Int.emod_lt_of_pos (i - 1) hk; omega
      · have := Int.emod_add_ediv_mul (i - 1) k; omega
    rw [show i - 1 = r - 1 + n * k by omega, show i + 1 = r + 1 + n * k by omega,
      repeat_shift _ hk, repeat_shift _ hk, repeat_eq hk he (by omega) (by omega)]
    apply (MulAction.injective (g ^ n)).ne
    rcases hrk.eq_or_lt with rfl | hr
    · rw [show r + 1 = 1 + 1 * r by ring, repeat_shift _ hk, zpow_one,
        repeat_eq hk he (by omega) (by omega)]
      exact hj
    · rw [repeat_eq hk he (by omega) (by omega)]
      exact hs r hr0 hr

/-- A distance-preserving self-map of a tree shifting a line forward has no fixed vertex. -/
public theorem no_fixed (u : Line T f) (ht : T.IsTree)
    (h : ∀ a b, T.dist (f a) (f b) = T.dist a b) (x : V) : f x ≠ x := by
  intro hx
  have hd (n : ℕ) : T.dist (u.v (n * u.k)) x = T.dist (u.v 0) x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← u.period, ← ih]
      simpa only [hx] using h (u.v (n * u.k)) x
  let n := 2 * T.dist (u.v 0) x + 1
  have hl : T.dist (u.v (n * u.k)) (u.v 0) ≤ T.dist (u.v (n * u.k)) x + T.dist x (u.v 0) :=
    ht.connected.dist_triangle
  rw [hd, SimpleGraph.dist_comm (u := x)] at hl
  have hlen := u.iso ht (n * u.k) 0
  have hn : (n : ℤ) ≤ n * u.k := by nlinarith [u.pos]
  rw [sub_zero, abs_of_nonneg (by omega)] at hlen
  unfold n at *
  omega

/-- Transport a shifted line by an element of a group acting by graph automorphisms.
The conjugate element shifts the transported line forward by the same period. -/
@[expose] public def conjugate (ha : ∀ (a : H) {x y : V}, T.Adj x y → T.Adj (a • x) (a • y))
    {g : H} (a : H) (u : Line T (g • ·)) : Line T ((a * g * a⁻¹) • ·) where
  v i := a • u.v i
  k := u.k
  pos := u.pos
  period i := by
    rw [mul_smul, inv_smul_smul, mul_smul, ← u.period]
  adj i := ha a (u.adj i)
  straight i := (MulAction.injective a).ne (u.straight i)

/-- On a tree, every vertex on a path between two fixed vertices of a graph
automorphism is fixed by that automorphism. -/
public theorem fixes_path (ht : T.IsTree) (a : T ≃g T) {x y : V} (hx : a x = x)
    (hy : a y = y) {p : T.Walk x y} (hp : p.IsPath) (n : ℕ) :
    a (p.getVert n) = p.getVert n := by
  let q := (p.map a.toHom).copy hx hy
  have hq : q.IsPath := (SimpleGraph.Walk.isPath_copy _ _ _).mpr
    (SimpleGraph.Walk.IsPath.map (f := a.toHom) a.injective hp)
  have he := congrArg (fun w : T.Walk x y ↦ w.getVert n)
    ((ht.existsUnique_path _ _).unique hq hp)
  simp only [q, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_map] at he
  exact he

/-- For an adjacency-preserving group action on a tree, an element moving
each vertex to a distinct, nonadjacent vertex shifts a line forward. -/
public theorem exists_of_moves (ht : T.IsTree)
    (ha : ∀ (a : H) {x y : V}, T.Adj x y → T.Adj (a • x) (a • y)) {g : H}
    (hn : ∀ x : V, g • x ≠ x) (hd : ∀ x : V, ¬T.Adj x (g • x)) :
    Nonempty (Line T (g • ·)) := by
  classical
  obtain ⟨u⟩ := ht.connected.nonempty
  have hex : ∃ n, ∃ x : V, T.dist x (g • x) = n := ⟨_, u, rfl⟩
  obtain ⟨x, hx⟩ := Nat.find_spec hex
  have hmin (y : V) : T.dist x (g • x) ≤ T.dist y (g • y) :=
    hx.le.trans (Nat.find_min' hex ⟨y, rfl⟩)
  obtain ⟨p, hp⟩ := ht.connected.exists_walk_length_eq_dist x (g • x)
  have h0 : p.length ≠ 0 := fun e ↦ hn x
    ((ht.connected.dist_eq_zero_iff.mp (hp.symm.trans e)).symm)
  have h1 : p.length ≠ 1 := fun e ↦ hd x
    (SimpleGraph.dist_eq_one_iff_adj.mp (hp.symm.trans e))
  let k := (p.length : ℤ)
  let v := fun i : ℤ ↦ p.getVert i.toNat
  have had (i : ℤ) (hi : 0 ≤ i) (hi' : i < k) : T.Adj (v i) (v (i + 1)) := by
    unfold v
    rw [show (i + 1).toNat = i.toNat + 1 by omega]
    exact p.adj_getVert_succ (by unfold k at hi'; omega)
  have hs (i : ℤ) (hi : 0 < i) (hi' : i < k) : v (i - 1) ≠ v (i + 1) := by
    unfold k at hi'
    intro he
    have he' := (p.isPath_of_length_eq_dist hp).getVert_injOn
      (show (i - 1).toNat ≤ p.length by omega) (show (i + 1).toNat ≤ p.length by omega) he
    omega
  have hk : 2 ≤ k := by unfold k; omega
  refine ⟨ofPeriod ha g v k (by omega) (by simp [v, k]) had hs ?_⟩
  intro he
  have hc := interval_dist ht v 1 (k - 1) (by omega)
    (fun i h h' ↦ had i (by omega) (by omega)) (fun i h h' ↦ hs i (by omega) (by omega))
  rw [he] at hc
  have hl := hmin (v 1)
  unfold k at hc
  omega

/-- A group element shifting a line on a tree cannot square to one. -/
public theorem sq_ne_one (ht : T.IsTree) {g : H} (u : Line T (g • ·)) : g * g ≠ 1 := by
  intro h
  have he : u.v (0 + u.k + u.k) = u.v 0 := by
    rw [← u.period, ← u.period, ← mul_smul, h, one_smul]
  have hl := u.iso ht (0 + u.k + u.k) 0
  rw [he, SimpleGraph.dist_self, Nat.cast_zero, eq_comm, abs_eq_zero] at hl
  have := u.pos
  omega

variable {g : H}

/-- The subgroup acting by translations on the given indexed line. -/
@[expose] public def shifts (u : Line T (g • ·)) : Subgroup H where
  carrier := {a | ∃ d : ℤ, ∀ i, a • u.v i = u.v (i + d)}
  one_mem' := ⟨0, fun i ↦ by simp⟩
  mul_mem' := by
    rintro a b ⟨j, hj⟩ ⟨k, hk⟩
    exact ⟨k + j, fun i ↦ by rw [mul_smul, hk, hj, add_assoc]⟩
  inv_mem' := by
    rintro a ⟨j, hj⟩
    exact ⟨-j, fun i ↦ by rw [inv_smul_eq_iff, hj]; simp⟩

private lemma reorient (u : Line T (g • ·)) {x : H} {d : ℤ} (hd : d ≠ 0)
    (hx : ∀ i, x • u.v i = u.v (i + d)) :
    ∃ w : Line T (x • ·), w.v = u.v ∨ w.v = fun i ↦ u.v (-i) := by
  rcases lt_or_gt_of_ne hd with h | h
  · refine ⟨⟨fun i ↦ u.v (-i), -d, by omega, ?_, ?_, ?_⟩, Or.inr rfl⟩
    · intro i
      rw [hx, show -(i + -d) = -i + d by omega]
    · intro i
      convert (u.adj (-(i + 1))).symm using 2
      omega
    · intro i
      rw [show -(i - 1) = -i + 1 by omega, show -(i + 1) = -i - 1 by omega]
      exact (u.straight (-i)).symm
  · exact ⟨⟨u.v, d, h, hx, u.adj, u.straight⟩, Or.inl rfl⟩

/-- Suppose a group acts by isometries preserving adjacency on a tree, and an
element conjugates a nonzero translation on a line to a nonzero translation
on the same line. The conjugator acts there by translation or reflection. -/
public theorem shift_or_reflect (u : Line T (g • ·)) (ht : T.IsTree)
    (ha : ∀ (a : H) {x y : V}, T.Adj x y → T.Adj (a • x) (a • y))
    (hi : ∀ (a : H) (x y : V), T.dist (a • x) (a • y) = T.dist x y)
    {a x : H} {d e : ℤ} (hd : d ≠ 0) (he : e ≠ 0)
    (hx : ∀ i, x • u.v i = u.v (i + d))
    (hy : ∀ i, (a * x * a⁻¹) • u.v i = u.v (i + e)) :
    a ∈ u.shifts ∨ ∃ j : ℤ, ∀ i, a • u.v i = u.v (j - i) := by
  obtain ⟨w, hw⟩ := reorient u hd hx
  obtain ⟨v, hv⟩ := reorient u he hy
  obtain ⟨j, hj⟩ := align ht (hi _) (conjugate ha a w) v
  change ∀ i, a • w.v i = v.v (j + i) at hj
  rcases hw with hw | hw <;> rcases hv with hv | hv <;> rw [hw, hv] at hj
  · exact Or.inl ⟨j, fun i ↦ by rw [hj, add_comm]⟩
  · exact Or.inr ⟨-j, fun i ↦ by simpa [sub_eq_add_neg, neg_add, add_comm] using hj i⟩
  · exact Or.inr ⟨j, fun i ↦ by simpa [sub_eq_add_neg] using hj (-i)⟩
  · exact Or.inl ⟨-j, fun i ↦ by
      have h := hj (-i)
      simpa only [neg_neg, show -(j + -i) = i + -j by omega] using h⟩

end Line

end MathlibExt.GroupTheory.CentralizerBlocks
