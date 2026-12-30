/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RayIntersectionClique.Array

/-!
# Five positions per site

A site expands to a path of length four. Taking three positions forces all three even
positions, while the two odd ones are always available if the site is not selected.
Path edges go on the page opposite any external incidence at their even endpoint.
The resulting layout has at most one incoming and one outgoing chord per page and position.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Book

/-- A list without repeated chords, with each chord oriented to the right within `n` positions,
at most one incoming and one outgoing chord per position per page, and no strict interleaving
on a page. -/
structure Layout (n : ℕ) (es : List Edge) : Prop where
  nodup : es.Nodup
  bounds : ∀ e ∈ es, e.x < e.y ∧ e.y < n
  source : ∀ e ∈ es, ∀ f ∈ es, e.high = f.high → e.x = f.x → e = f
  target : ∀ e ∈ es, ∀ f ∈ es, e.high = f.high → e.y = f.y → e = f
  nested : ∀ e ∈ es, ∀ f ∈ es, e.high = f.high → ¬ (e.x < f.x ∧ f.x < e.y ∧ e.y < f.y)

/-- Incidence with a lower external chord forces the path edge to the upper page. -/
def otherPage (es : List Edge) (z : ℕ) : Bool :=
  es.any fun e => !e.high && (e.x == z || e.y == z)

/-- The left or right endpoint that has even local offset. -/
def socket (x : ℕ) := x + x % 5 % 2

/-- An external chord, or an adjacent pair of positions within one site on the assigned page. -/
def enabled (es : List Edge) (e : Edge) : Bool :=
  es.any (fun f => f.high == e.high && f.x == e.x && f.y == e.y) ||
    (e.x % 5 < 4 && e.y == e.x + 1 && e.high == otherPage es (socket e.x))

/-- Enumerate all addresses in page, source, target order. -/
def addresses (n : ℕ) : List Edge :=
  ([false, true].product ((List.range n).product (List.range n))).map fun q =>
    ⟨q.1, q.2.1, q.2.2⟩

/-- Retain the enabled addresses whose endpoints are both below `5 * v`. -/
def splitEdges (v : ℕ) (es : List Edge) := (addresses (5 * v)).filter (enabled es)

/-- Independent choices of positions in a layout. -/
def Independent (es : List Edge) (g : ℕ → Bool) :=
  ∀ e ∈ es, g e.x = true → g e.y = false

private theorem addresses_nodup (n : ℕ) : (addresses n).Nodup := by
  have hp : [false, true].Nodup := by decide
  apply (hp.product (List.nodup_range.product List.nodup_range)).map
  rintro ⟨p, a, b⟩ ⟨q, c, d⟩ h
  simpa using h

private theorem mem_addresses {n : ℕ} {e : Edge} : e ∈ addresses n ↔ e.x < n ∧ e.y < n := by
  rcases e with ⟨p, x, y⟩
  cases p <;> simp [addresses]

/-- Membership in the split layout, with both position bounds explicit. -/
theorem mem_split {v : ℕ} {es : List Edge} {e : Edge} :
    e ∈ splitEdges v es ↔ e.x < 5 * v ∧ e.y < 5 * v ∧ (e ∈ es ∨
      e.x % 5 < 4 ∧ e.y = e.x + 1 ∧ e.high = otherPage es (socket e.x)) := by
  have h (f : Edge) : (f.high = e.high ∧ f.x = e.x) ∧ f.y = e.y ↔ f = e := by
    cases f; cases e; simp [and_assoc]
  simp [splitEdges, mem_addresses, enabled, List.any_eq_true, h, and_assoc]

private theorem unused {v : ℕ} {es : List Edge} (hb : ∀ e ∈ es, Bounded v e)
    (ha : ∀ e ∈ es, ∀ f ∈ es, Apart e f)
    {e : Edge} (he : e ∈ es) {z : ℕ} (h : e.x = z ∨ e.y = z) : otherPage es z ≠ e.high := by
  cases hp : e.high
  · have ht : otherPage es z = true := by
      rw [otherPage, List.any_eq_true]
      exact ⟨e, he, by simp [hp, h]⟩
    simp [ht]
  · intro ht
    simp only [otherPage, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', beq_iff_eq] at ht
    obtain ⟨f, hf, hp', hz⟩ := ht
    have := ha e he f hf
    have h₁ := (hb e he).1
    have h₂ := (hb f hf).1
    unfold Apart at this
    grind

private def Short (es : List Edge) (e : Edge) :=
  e.x % 5 < 4 ∧ e.y = e.x + 1 ∧ e.high = otherPage es (socket e.x)

private theorem external_short {v : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, Bounded v e) (ha : ∀ e ∈ es, ∀ f ∈ es, Apart e f)
    {e f : Edge} (he : e ∈ es) (hf : Short es f) (hp : e.high = f.high) :
    e.x ≠ f.x ∧ e.y ≠ f.y := by
  obtain ⟨_, _, hx, hy⟩ := hb e he
  obtain ⟨_, h₁, h₂⟩ := hf
  have hs := hp.trans h₂
  have h : ¬ (e.x = socket f.x ∨ e.y = socket f.x) :=
    fun h => unused hb ha he h hs.symm
  unfold socket at h
  omega

private theorem unique {v : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, Bounded v e) (ha : ∀ e ∈ es, ∀ f ∈ es, Apart e f)
    {e f : Edge} (he : e ∈ splitEdges v es) (hf : f ∈ splitEdges v es) (hp : e.high = f.high)
    (h : e.x = f.x ∨ e.y = f.y) : e = f := by
  rcases (mem_split.mp he).2.2 with he | he <;> rcases (mem_split.mp hf).2.2 with hf | hf
  · have := ha e he f hf
    have := hb e he
    have := hb f hf
    unfold Apart Bounded at *
    grind
  · have := external_short hb ha he hf hp
    tauto
  · have := external_short hb ha hf he hp.symm
    grind
  · cases e; cases f; simp only [Edge.mk.injEq] at *; grind

/-- If external chords are bounded on `v` sites and pairwise satisfy `Apart`, adding the paths
gives a valid layout on `5 * v` positions. -/
theorem layout {v : ℕ} {es : List Edge} (hb : ∀ e ∈ es, Bounded v e)
    (ha : ∀ e ∈ es, ∀ f ∈ es, Apart e f) : Layout (5 * v) (splitEdges v es) := by
  refine ⟨(addresses_nodup _).filter _, ?_, fun _ he _ hf hp h => unique hb ha he hf hp (.inl h),
    fun _ he _ hf hp h => unique hb ha he hf hp (.inr h), ?_⟩
  · intro e he
    obtain ⟨_, hy, h⟩ := mem_split.mp he
    refine ⟨?_, hy⟩
    rcases h with h | h
    · exact (hb e h).1
    · omega
  · intro e he f hf hp hc
    rcases (mem_split.mp he).2.2 with he | he <;> rcases (mem_split.mp hf).2.2 with hf | hf
    · have := ha e he f hf
      unfold Apart at this
      grind
    all_goals omega

/-- The split array with all paths included is a valid layout on `5 * (471 * (m * n))`
positions. -/
theorem array_layout (m n : ℕ) (bits : List Bool) :
    Layout (5 * (471 * (m * n))) (splitEdges (471 * (m * n)) (board m n bits)) :=
  layout (fun _ he => board_bound he) (fun _ he _ hf => board_apart he hf)

private def Path (g : ℕ → Bool) := ∀ r < 4, g r = true → g (r + 1) = false

private theorem independent_split {v : ℕ} {es : List Edge} (hb : ∀ e ∈ es, Bounded v e)
    (g : ℕ → Bool) : Independent (splitEdges v es) g ↔
      Independent es g ∧ ∀ i < v, Path (part 5 i g) := by
  constructor
  · intro h
    constructor
    · intro e he
      have h₁ := hb e he
      exact h e (mem_split.mpr ⟨h₁.1.trans h₁.2.1, h₁.2.1, Or.inl he⟩)
    · intro i hi r hr
      let x := 5 * i + r
      have hh := h ⟨otherPage es (socket x), x, x + 1⟩
        (mem_split.mpr ⟨by dsimp [x]; omega, by dsimp [x]; omega,
          .inr ⟨by dsimp [x]; omega, rfl, rfl⟩⟩)
      simpa [part, x, Nat.add_assoc] using hh
  · rintro ⟨h, hp⟩ e he
    obtain ⟨hx, _, h'⟩ := mem_split.mp he
    rcases h' with h' | ⟨hr, rfl', _⟩
    · exact h e h'
    · have hh := hp (e.x / 5) (by omega) (e.x % 5) hr
      unfold part at hh
      rw [← Nat.add_assoc, Nat.div_add_mod] at hh
      rwa [rfl']

private def full (g : ℕ → Bool) := g 0 && g 2 && g 4

private theorem path_bound {g : ℕ → Bool} (h : Path g) : score 5 g ≤ 2 + (full g).toNat := by
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  change [0, 1, 2, 3, 4].countP g ≤ _
  revert h₀ h₁ h₂ h₃
  simp only [List.countP_cons, List.countP_nil, full, Nat.reduceAdd, Bool.toNat]
  grind

private def expand (f : ℕ → Bool) (x : ℕ) :=
  if x % 5 % 2 = 0 then f (x / 5) else !f (x / 5)

private theorem path_expand (f : ℕ → Bool) (i : ℕ) :
    Path (part 5 i (expand f)) ∧ score 5 (part 5 i (expand f)) = 2 + (f i).toNat := by
  have h (r : ℕ) (hr : r < 5) :
      part 5 i (expand f) r = if r % 2 = 0 then f i else !f i := by
    simp [part, expand, Nat.mul_add_div, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]
  constructor
  · intro r hr
    rw [h _ (by omega), h _ (by omega)]
    split_ifs <;> first | omega | simp
  · change [0, 1, 2, 3, 4].countP _ = _
    simp only [List.countP_cons, h _ (by decide : 0 < 5), h _ (by decide : 1 < 5),
      h _ (by decide : 2 < 5), h _ (by decide : 3 < 5), h _ (by decide : 4 < 5)]
    cases f i <;> simp

private theorem score_succ (f : ℕ → Bool) (v : ℕ) :
    score (v + 1) f = score v f + [v].countP f := by
  simp only [score, List.range_succ, List.countP_append]

private theorem assemble_bound {g f : ℕ → Bool} {v : ℕ}
    (h : ∀ i < v, score 5 (part 5 i g) ≤ 2 + (f i).toNat) :
    score (5 * v) g ≤ score v f + 2 * v := by
  induction v with
  | zero => simp [score]
  | succ v ih =>
    have h₁ := h v (by omega)
    have h₂ := ih (fun i hi => h i (by omega))
    rw [Nat.mul_succ, score_add, Nat.mul_succ, score_succ f]
    change score (5 * v) g + score 5 (part 5 v g) ≤ score v f + [v].countP f + _
    cases h₃ : f v <;> simp [h₃] at h₁ ⊢ <;> omega

private theorem score_expand (f : ℕ → Bool) (v : ℕ) :
    score (5 * v) (expand f) = score v f + 2 * v := by
  induction v with
  | zero => simp [score]
  | succ v ih =>
    rw [Nat.mul_succ, score_add, ih, Nat.mul_succ]
    change score v f + 2 * v + score 5 (part 5 v (expand f)) = _
    rw [(path_expand f v).2, score_succ f]
    cases h : f v <;> simp [h] <;> omega

private theorem full_of {g : ℕ → Bool} {x : ℕ} (hx : x % 5 % 2 = 0)
    (h : full (part 5 (x / 5) g) = true) : g x = true := by
  simp only [full, part, Bool.and_eq_true] at h
  have he : x = 5 * (x / 5) + 0 ∨ x = 5 * (x / 5) + 2 ∨ x = 5 * (x / 5) + 4 := by omega
  rcases he with he | he | he
  · exact he.symm ▸ h.1.1
  · exact he.symm ▸ h.1.2
  · exact he.symm ▸ h.2

/-- For chords bounded on `v` sites, an independent selection of at least `k` whole sites
exists exactly when the split layout admits at least `k + 2 * v` independent positions. -/
theorem split_iff {v : ℕ} {es : List Edge} (hb : ∀ e ∈ es, Bounded v e) (k : ℕ) :
    (∃ g, Independent (splitEdges v es) g ∧ k + 2 * v ≤ score (5 * v) g) ↔
      ∃ f, Whole es f ∧ k ≤ score v f := by
  constructor
  · rintro ⟨g, hg, hs⟩
    obtain ⟨he, hp⟩ := (independent_split hb g).mp hg
    let f := fun i => full (part 5 i g)
    have hle := assemble_bound (f := f) (g := g) (v := v) fun i hi => path_bound (hp i hi)
    refine ⟨f, ?_, by omega⟩
    intro e h hx
    obtain ⟨_, _, ha, hb⟩ := hb e h
    have hy := he e h (full_of ha hx)
    exact Bool.eq_false_iff.mpr fun h' => by rw [full_of hb h'] at hy; contradiction
  · rintro ⟨f, hf, hs⟩
    refine ⟨expand f, (independent_split hb _).mpr ⟨?_, fun i _ => (path_expand f i).1⟩,
      by rw [score_expand]; omega⟩
    intro e he
    obtain ⟨_, _, hx, hy⟩ := hb e he
    simpa [expand, hx, hy] using hf e he

/-- For `m` rows of positive width `n`, consistent signals exist exactly when the split layout
admits at least `230 * (m * n) + 2 * (471 * (m * n))` independent positions. -/
theorem spine_iff (m n : ℕ) (hn : 0 < n) (bits : List Bool) :
    (∃ g, Independent (splitEdges (471 * (m * n)) (board m n bits)) g ∧
      230 * (m * n) + 2 * (471 * (m * n)) ≤ score (5 * (471 * (m * n))) g) ↔
      ∃ w v, Grid.Signals m n bits w v :=
  (split_iff (fun _ h => board_bound h) _).trans (board_iff m n hn bits)

end MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Book
