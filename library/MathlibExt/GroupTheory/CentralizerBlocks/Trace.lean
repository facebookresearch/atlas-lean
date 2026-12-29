/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CentralizerBlocks.CosetTree
public import MathlibExt.GroupTheory.CentralizerBlocks.Line
public import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Tactic

/-!
# Reading marked segments on directed axes

In a tree with an invariant integer label on turns, record the labels on both sides
of an ordered two-edge arc. To recognize a marker we require both labels to equal
the same nonzero multiple of ten. Short segments can therefore have one unrestricted
internal turn. At junctions of the segments below the label lies between −4 and 4.
-/

namespace MathlibExt.GroupTheory.CentralizerBlocks.Trace

variable {H V : Type} [Group H] [MulAction H V]

/-- A tree action with an invariant vertex type and turn label. At the chosen vertex,
the turn from direction `i` to direction `j` has label `j - i`. Each nonzero code
has a distinguished ordered triple of vertices with trivial stabilizer. -/
public structure Geometry (H V : Type) [Group H] [MulAction H V] where
  /-- The underlying graph. -/
  tree : SimpleGraph V
  /-- The graph is a tree. -/
  acyclic : tree.IsTree
  /-- Every group element preserves adjacency. -/
  move : ∀ (a : H) {x y : V}, tree.Adj x y → tree.Adj (a • x) (a • y)
  /-- Every group element preserves distances. -/
  dist : ∀ (a : H) (x y : V), tree.dist (a • x) (a • y) = tree.dist x y
  /-- The common starting vertex of segments. -/
  root : V
  /-- Indexed directions at the starting vertex. -/
  dir : ℤ → V
  /-- The invariant vertex type used to distinguish middle vertices. -/
  side : V → Bool
  /-- Group elements preserve the type. -/
  side_move : ∀ (a : H) (x : V), side (a • x) = side x
  /-- An integer observable on vertex triples. -/
  label : V → V → V → ℤ
  /-- Simultaneous translation does not change the label. -/
  shift : ∀ (a : H) (x y z : V), label (a • x) (a • y) (a • z) = label x y z
  /-- Values on the distinguished directions. -/
  value : ∀ i j, label (dir i) root (dir j) = j - i
  /-- The ordered middle arc for each marker code. -/
  mid : ℤ → V × V × V
  /-- Each nonzero marker has a free orbit of ordered arcs. -/
  free : ∀ k, k ≠ 0 → ∀ a b : H, a • mid k = b • mid k → a = b

variable {M : Geometry H V} {J : Subgroup H} {g h : H} {p q r s : ℤ}

/-- The ordered arc centered at index `i`. -/
@[expose] public def arc (v : ℤ → V) (i : ℤ) : V × V × V :=
  (v (i - 1), v i, v (i + 1))

/-- A marker of code `k` has a middle vertex of the opposite type to the root,
and both adjacent turns have the same label `10 * k`, with `k ≠ 0`. -/
@[expose] public def Hit (M : Geometry H V) (v : ℤ → V) (i k : ℤ) : Prop :=
  k ≠ 0 ∧ M.side (v i) ≠ M.side M.root ∧
    M.label (v (i - 2)) (v (i - 1)) (v i) = 10 * k ∧
    M.label (v i) (v (i + 1)) (v (i + 2)) = 10 * k

-- Reduce any five consecutive values, after translation, to the source window.
private lemma window {v w : ℤ → V} {i j : ℤ} (a : H)
    (he : ∀ t : ℤ, -2 ≤ t → t ≤ 2 → w (j + t) = a • v (i + t)) (k : ℤ) :
    (Hit M w j k ↔ Hit M v i k) ∧ arc w j = a • arc v i := by
  have h0 := he 0 (by decide) (by decide)
  have hl := he (-1) (by decide) (by decide)
  have hll := he (-2) (by decide) (by decide)
  have hr := he 1 (by decide) (by decide)
  have hrr := he 2 (by decide) (by decide)
  simp only [add_zero] at h0
  change w (j - 1) = a • v (i - 1) at hl
  change w (j - 2) = a • v (i - 2) at hll
  unfold Hit arc
  rw [h0, hl, hll, hr, hrr, M.shift, M.shift, M.side_move]
  exact ⟨Iff.rfl, rfl⟩

/-- A nonbacktracking path of at least two steps from the root to its translate
by `g`, with initial direction `p` and return direction `-q` in the final frame.
Both codes lie between −2 and 2 inclusive. Each complete marker window
identifies the middle arc up to translation by `J`. -/
public structure Segment (M : Geometry H V) (J : Subgroup H) (g : H) (p q : ℤ) where
  /-- The number of edges. -/
  n : ℤ
  /-- At least two edges occur. -/
  size : 2 ≤ n
  /-- The vertex sequence, used on the closed interval from zero to `n`. -/
  v : ℤ → V
  /-- The initial vertex. -/
  start : v 0 = M.root
  /-- The final vertex. -/
  finish : v n = g • M.root
  /-- The first step. -/
  first : v 1 = M.dir p
  /-- The last step read backwards. -/
  last : v (n - 1) = g • M.dir (-q)
  /-- Bound on the incoming code. -/
  left : -2 ≤ p ∧ p ≤ 2
  /-- Bound on the outgoing code. -/
  right : -2 ≤ q ∧ q ≤ 2
  /-- Each step is an edge. -/
  adj : ∀ i, 0 ≤ i → i < n → M.tree.Adj (v i) (v (i + 1))
  /-- No step reverses its predecessor. -/
  straight : ∀ i, 0 < i → i < n → v (i - 1) ≠ v (i + 1)
  /-- A complete marker window identifies its middle arc up to a subgroup prefix. -/
  read : ∀ i, 2 ≤ i → i + 2 ≤ n → ∀ k, Hit M v i k → ∃ a ∈ J, arc v i = a • M.mid k

namespace Segment

/-- Some complete marker window lies inside this segment. -/
@[expose] public def Active (u : Segment M J g p q) : Prop :=
  ∃ i, 2 ≤ i ∧ i + 2 ≤ u.n ∧ ∃ k, Hit M u.v i k

/-- The translating element of a segment moves the root. -/
public theorem moves (u : Segment M J g p q) : g • M.root ≠ M.root := by
  have hn := u.size
  have hd := Line.interval_dist M.acyclic u.v 0 u.n (by omega) u.adj u.straight
  intro he
  rw [u.start, u.finish, he, SimpleGraph.dist_self] at hd
  omega

private def join (u : Segment M J g p q) (w : Segment M J h r s) (i : ℤ) : V :=
  if i ≤ u.n then u.v i else g • w.v (i - u.n)

private lemma join_left (u : Segment M J g p q) (w : Segment M J h r s) {i : ℤ}
    (hi : i ≤ u.n) : join u w i = u.v i := ite_eq_left hi

private lemma join_right (u : Segment M J g p q) (w : Segment M J h r s) {i : ℤ}
    (hi : u.n ≤ i) : join u w i = g • w.v (i - u.n) := by
  rcases hi.eq_or_lt with rfl | hl
  · simp [join, u.finish, w.start]
  · exact ite_eq_right hl.not_ge

private lemma seam (u : Segment M J g p q) (w : Segment M J h r s) :
    M.label (join u w (u.n - 1)) (join u w u.n) (join u w (u.n + 1)) = r + q := by
  rw [join_left _ _ (by omega), join_left _ _ le_rfl, join_right _ _ (by omega),
    show u.n + 1 - u.n = 1 by omega, u.last, u.finish, w.first, M.shift, M.value]
  omega

private lemma separate (M : Geometry H V) (hne : q + r ≠ 0) :
    M.dir (-q) ≠ M.dir r := by
  intro h
  have he := M.value (-q) r
  rw [h, M.value] at he
  omega

private lemma avoid {v : ℤ → V} {i k : ℤ} (h : Hit M v i k) (j : ℤ)
    (ht : M.side (v j) = M.side M.root)
    (hb : -4 ≤ M.label (v (j - 1)) (v j) (v (j + 1)) ∧
      M.label (v (j - 1)) (v j) (v (j + 1)) ≤ 4) :
    i + 2 ≤ j ∨ j + 2 ≤ i := by
  obtain ⟨hk, hn, hl, hr⟩ := h
  by_contra! hc
  obtain rfl | rfl | rfl : j = i - 1 ∨ j = i ∨ j = i + 1 := by omega
  · rw [show i - 1 - 1 = i - 2 by omega, sub_add_cancel, hl] at hb
    omega
  · exact hn ht
  · rw [add_sub_cancel_right, show i + 1 + 1 = i + 2 by omega, hr] at hb
    omega

private lemma join_window_left (u : Segment M J g p q) (w : Segment M J h r s)
    {i : ℤ} (hi : i + 2 ≤ u.n) (k : ℤ) :
    (Hit M (join u w) i k ↔ Hit M u.v i k) ∧ arc (join u w) i = arc u.v i := by
  simpa only [one_smul] using window (M := M) (w := join u w) (v := u.v)
    (i := i) (j := i) (1 : H) (fun t _ ht ↦ by rw [join_left _ _ (by omega), one_smul]) k

private lemma join_window_right (u : Segment M J g p q) (w : Segment M J h r s)
    {i : ℤ} (hi : u.n + 2 ≤ i) (k : ℤ) :
    (Hit M (join u w) i k ↔ Hit M w.v (i - u.n) k) ∧
      arc (join u w) i = g • arc w.v (i - u.n) := by
  apply window
  intro t ht _
  rw [join_right _ _ (by omega), show i + t - u.n = i - u.n + t by omega]

/-- Concatenating two segments after translating the second by the first group
element preserves recognition and any existing marker when that element belongs
to `J` and the junction codes do not cancel. -/
public theorem append (u : Segment M J g p q) (w : Segment M J h r s)
    (hg : g ∈ J) (hne : q + r ≠ 0) :
    ∃ a : Segment M J (g * h) p s, u.Active ∨ w.Active → a.Active := by
  have hu := u.size
  have hw := w.size
  refine ⟨⟨u.n + w.n, by omega, join u w, ?_, ?_, ?_, ?_, u.left, w.right, ?_, ?_, ?_⟩, ?_⟩
  · rw [join_left _ _ (by omega), u.start]
  · rw [join_right _ _ (by omega), add_sub_cancel_left, w.finish, mul_smul]
  · rw [join_left _ _ (by omega), u.first]
  · rw [join_right _ _ (by omega), show u.n + w.n - 1 - u.n = w.n - 1 by omega,
      w.last, mul_smul]
  · intro i hi hi'
    by_cases hiu : i < u.n
    · rw [join_left _ _ hiu.le, join_left _ _ (by omega)]
      exact u.adj i hi hiu
    · rw [join_right _ _ (by omega), join_right _ _ (by omega),
        show i + 1 - u.n = i - u.n + 1 by omega]
      exact M.move g (w.adj _ (by omega) (by omega))
  · intro i hi hi'
    rcases lt_trichotomy i u.n with hl | rfl | hr
    · rw [join_left _ _ (by omega), join_left _ _ (by omega)]
      exact u.straight i hi hl
    · rw [join_left _ _ (by omega), join_right _ _ (by omega), u.last,
        show u.n + 1 - u.n = 1 by omega, w.first]
      exact (MulAction.injective g).ne (separate M hne)
    · rw [join_right _ _ (by omega), join_right _ _ (by omega),
        show i - 1 - u.n = i - u.n - 1 by omega, show i + 1 - u.n = i - u.n + 1 by omega]
      exact (MulAction.injective g).ne (w.straight _ (by omega) (by omega))
  · intro i hi hi' k hhit
    have hside : M.side (join u w u.n) = M.side M.root := by
      rw [join_left _ _ le_rfl, u.finish, M.side_move]
    rcases avoid hhit u.n hside (by
      rw [seam]
      have := u.right
      have := w.left
      omega) with hl | hr
    · obtain ⟨he, he'⟩ := join_window_left u w hl k
      rw [he']
      exact u.read _ hi hl _ (he.mp hhit)
    · obtain ⟨he, he'⟩ := join_window_right u w hr k
      obtain ⟨a, ha, heq⟩ := w.read (i - u.n) (by omega) (by omega) k (he.mp hhit)
      exact ⟨g * a, J.mul_mem hg ha, by rw [he', heq, mul_smul]⟩
  · rintro (⟨i, hi, hi', k, hk⟩ | ⟨i, hi, hi', k, hk⟩)
    · exact ⟨i, hi, by dsimp; omega, k, (join_window_left u w hi' k).1.mpr hk⟩
    · refine ⟨u.n + i, by omega, by dsimp; omega, k,
        (join_window_right u w (i := u.n + i) (by omega) k).1.mpr ?_⟩
      rwa [add_sub_cancel_left]

end Segment

/-- An element has a marked axis if it shifts a directed line containing a marker
and every marker on that line identifies its middle arc up to translation by `J`. -/
@[expose] public def Marked (M : Geometry H V) (J : Subgroup H) (g : H) : Prop :=
  ∃ u : Line M.tree (g • ·), (∃ i k, Hit M u.v i k) ∧
    ∀ i k, Hit M u.v i k → ∃ a ∈ J, arc u.v i = a • M.mid k

namespace Segment

private lemma tile_window (u : Segment M J g p q) {i : ℤ} (hi : 2 ≤ i) (hi' : i + 2 ≤ u.n)
    (k : ℤ) :
    (Hit M (Line.tile g u.n u.v) i k ↔ Hit M u.v i k) ∧
      arc (Line.tile g u.n u.v) i = arc u.v i := by
  have hn := u.size
  have he : u.v u.n = g • u.v 0 := by rw [u.start, u.finish]
  simpa only [one_smul] using window (M := M) (w := Line.tile g u.n u.v) (v := u.v)
    (i := i) (j := i) (1 : H) (fun t ht ht' ↦ by
      rw [Line.repeat_eq (by omega) he (by omega) (by omega), one_smul]) k

-- Check every junction of the periodic extension, including the copy before zero.
private lemma tile_seam (u : Segment M J g p q) (m : ℤ) :
    let v := Line.tile g u.n u.v
    M.side (v (m * u.n)) = M.side M.root ∧
      M.label (v (m * u.n - 1)) (v (m * u.n)) (v (m * u.n + 1)) = p + q := by
  have hn := u.size
  have hn' : 0 < u.n := by omega
  have he : u.v u.n = g • u.v 0 := by rw [u.start, u.finish]
  have h0 : Line.tile g u.n u.v (m * u.n) = g ^ m • M.root := by
    simpa only [zero_add, Line.repeat_eq hn' he le_rfl hn'.le, u.start] using
      Line.repeat_shift g hn' u.v 0 m
  have h1 : Line.tile g u.n u.v (m * u.n + 1) = g ^ m • M.dir p := by
    rw [add_comm, Line.repeat_shift g hn', Line.repeat_eq hn' he (by omega) (by omega), u.first]
  have hl : Line.tile g u.n u.v (m * u.n - 1) = g ^ m • M.dir (-q) := by
    rw [show m * u.n - 1 = u.n - 1 + (m - 1) * u.n by ring,
      Line.repeat_shift g hn', Line.repeat_eq hn' he (by omega) (by omega),
      u.last, ← mul_smul, ← zpow_add_one, sub_add_cancel]
  dsimp only
  rw [h0, h1, hl, M.side_move, M.shift, M.value]
  exact ⟨rfl, by omega⟩

/-- A segment for a member of `J` containing a marker and with noncancelling
terminal and initial codes gives a marked axis by periodic repetition. -/
public theorem marked (u : Segment M J g p q) (hg : g ∈ J)
    (hu : u.Active) (hcyc : q + p ≠ 0) : Marked M J g := by
  have hn := u.size
  have hk : 0 < u.n := by omega
  have he : u.v u.n = g • u.v 0 := by rw [u.start, u.finish]
  have hj : u.v (u.n - 1) ≠ g • u.v 1 := by
    rw [u.last, u.first]
    exact (MulAction.injective g).ne (separate M hcyc)
  refine ⟨Line.ofPeriod M.move g u.v u.n hk he u.adj u.straight hj, ?_, ?_⟩
  · obtain ⟨i, hi, hi', k, hh⟩ := hu
    exact ⟨i, k, (tile_window u hi hi' k).1.mpr hh⟩
  intro i k hhit
  let v := Line.tile g u.n u.v
  change Hit M v i k at hhit
  change ∃ a ∈ J, arc v i = a • M.mid k
  let j := i % u.n
  let m := i / u.n
  have hj0 : 0 ≤ j := Int.emod_nonneg _ hk.ne'
  have hjn : j < u.n := Int.emod_lt_of_pos _ hk
  have hi : j + m * u.n = i := Int.emod_add_ediv_mul _ _
  have ha (b : ℤ) : i + 2 ≤ b * u.n ∨ b * u.n + 2 ≤ i := by
    obtain ⟨ht, hl⟩ := tile_seam u b
    apply avoid hhit _ ht
    dsimp [v]
    rw [hl]
    have := u.left
    have := u.right
    omega
  have hlo := ha m
  have hup := ha (m + 1)
  rw [add_mul, one_mul] at hup
  obtain ⟨hh, harc⟩ := window (M := M) (v := v) (w := v) (i := j) (j := i) (g ^ m)
    (fun t _ _ ↦ by
      change Line.tile g u.n u.v (i + t) = _
      rw [show i + t = j + t + m * u.n by omega, Line.repeat_shift g hk]) k
  obtain ⟨hwin, hmid⟩ := tile_window u (i := j) (by omega) (by omega) k
  obtain ⟨a, ha, hea⟩ := u.read j (by omega) (by omega) k (hwin.mp (hh.mp hhit))
  refine ⟨g ^ m * a, J.mul_mem (J.zpow_mem hg m) ha, ?_⟩
  rw [harc, show arc v j = _ from hmid, hea, mul_smul]

end Segment

/-- An element conjugating two elements with marked axes for the same
geometry and subgroup `J` belongs to `J`. -/
public theorem Marked.conjugator (hu : Marked M J g) (hv : Marked M J h)
    {b : H} (he : b * g * b⁻¹ = h) : b ∈ J := by
  subst h
  obtain ⟨u, ⟨i, k, hi⟩, hr⟩ := hu
  obtain ⟨v, _, hs⟩ := hv
  obtain ⟨j, hj⟩ := Line.align M.acyclic (M.dist _) (Line.conjugate M.move b u) v
  obtain ⟨hh, harc⟩ := window (M := M) (v := u.v) (w := v.v) (i := i) (j := j + i) b
    (fun t _ _ ↦ by rw [add_assoc]; exact (hj (i + t)).symm) k
  obtain ⟨a, ha, he⟩ := hr i k hi
  obtain ⟨c, hc, hc'⟩ := hs _ k (hh.mpr hi)
  rw [he, ← mul_smul, hc'] at harc
  have eq := M.free k hi.1 _ _ harc
  rw [← mul_inv_cancel_right b a, ← eq]
  exact J.mul_mem hc (J.inv_mem ha)

/-- Suppose `A ≤ J` is malnormal in the ambient group and fixes a common vertex.
If every nonidentity member of `J` is conjugate within `J` either into `A` or to
an element with a marked axis relative to `J`, then `J` is malnormal. -/
public theorem malnormal (M : Geometry H V) (A : Subgroup H) (ha : A ≤ J)
    (hma : Malnormal A) (v : V) (hf : ∀ a ∈ A, a • v = v)
    (split : ∀ x ∈ J, x ≠ 1 → ∃ a ∈ J, a⁻¹ * x * a ∈ A ∨ Marked M J (a⁻¹ * x * a)) :
    Malnormal J := by
  intro b x hx hxj hyj
  let y := b * x * b⁻¹
  have hy : y ≠ 1 := by simpa [y] using hx
  obtain ⟨a, ha', hu⟩ := split x hxj hx
  obtain ⟨c, hc, hw⟩ := split y hyj hy
  let t := c⁻¹ * b * a
  have he : t * (a⁻¹ * x * a) * t⁻¹ = c⁻¹ * y * c := by unfold t y; group
  suffices ht : t ∈ J by
    rw [show b = c * t * a⁻¹ by unfold t; group]
    exact J.mul_mem (J.mul_mem hc ht) (J.inv_mem ha')
  rcases hu with hu | hu <;> rcases hw with hw | hw
  · have hx' : a⁻¹ * x * a ≠ 1 := by
      intro h
      apply hx
      calc
        x = a * (a⁻¹ * x * a) * a⁻¹ := by group
        _ = 1 := by rw [h]; group
    exact ha (hma _ _ hx' hu (by rw [he]; exact hw))
  · obtain ⟨l, _⟩ := hw
    apply (l.no_fixed M.acyclic (M.dist _) (t • v) ?_).elim
    rw [← he, mul_smul, inv_smul_smul, mul_smul, hf _ hu]
  · obtain ⟨l, _⟩ := hu
    apply (l.no_fixed M.acyclic (M.dist _) (t⁻¹ • v) ?_).elim
    have h := hf _ hw
    rw [← he, mul_smul, mul_smul] at h
    exact (eq_inv_smul_iff.mpr h)
  · exact hu.conjugator hw he

namespace Segment

/-- A nonbacktracking path of two or four steps from the root to its translate
by `g`, using direction zero at both ends in the corresponding frames, gives a
segment with both codes zero for any `J` if vertex two has the root type. -/
public def short (M : Geometry H V) (J : Subgroup H) (g : H) (v : ℤ → V) (n : ℤ)
    (hn : n = 2 ∨ n = 4) (hs : v 0 = M.root) (hf : v n = g • M.root)
    (ha : v 1 = M.dir 0) (hb : v (n - 1) = g • M.dir 0)
    (hc : M.side (v 2) = M.side M.root)
    (adj : ∀ i, 0 ≤ i → i < n → M.tree.Adj (v i) (v (i + 1)))
    (st : ∀ i, 0 < i → i < n → v (i - 1) ≠ v (i + 1)) :
    Segment M J g 0 0 := by
  refine ⟨n, by omega, v, hs, hf, ha, by simpa using hb, by decide, by decide, adj, st, ?_⟩
  intro i hi hi' k hh
  have he : i = 2 := by omega
  subst i
  exact (hh.2.1 hc).elim

/-- A nonbacktracking path of six steps from the root to its translate by `g`,
using directions `k` and `-k` in the two frames with `-2 ≤ k ≤ 2`, gives an active
segment of code `k` for any `J` if it has a hit of that code at index three,
the specified middle arc, and vertices of the root type at indices two and four. -/
public theorem six (M : Geometry H V) (J : Subgroup H) (g : H) (v : ℤ → V) (k : ℤ)
    (hk : -2 ≤ k ∧ k ≤ 2) (hs : v 0 = M.root) (hf : v 6 = g • M.root)
    (ha : v 1 = M.dir k) (hb : v 5 = g • M.dir (-k))
    (hc : M.side (v 2) = M.side M.root) (hd : M.side (v 4) = M.side M.root)
    (adj : ∀ i, 0 ≤ i → i < 6 → M.tree.Adj (v i) (v (i + 1)))
    (st : ∀ i, 0 < i → i < 6 → v (i - 1) ≠ v (i + 1))
    (hh : Hit M v 3 k) (he : arc v 3 = M.mid k) :
    ∃ u : Segment M J g k k, u.Active := by
  refine ⟨⟨6, by decide, v, hs, hf, ha, hb, hk, hk, adj, st, ?_⟩, 3, by decide,
    show (3 : ℤ) + 2 ≤ 6 by decide, k, hh⟩
  intro i hi hi' l hl
  obtain rfl | rfl | rfl : i = 2 ∨ i = 3 ∨ i = 4 := by omega
  · exact (hl.2.1 hc).elim
  · have h : k = l := by
      have := hl.2.2.1
      have := hh.2.2.1
      omega
    subst l
    exact ⟨1, J.one_mem, by rw [he, one_smul]⟩
  · exact (hl.2.1 hd).elim

end Segment

end MathlibExt.GroupTheory.CentralizerBlocks.Trace
