/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.WeightedObstruction

/-!
# Checking extensions in order of row size

Number the independent sets first by size, then by mask. In any nonempty completion sorted in
this order and within budget, the first row costs at most the remaining budget divided by the
number of rows still to choose. The search keeps the suffix starting at that row, which can be
used again.

The profiles of missed tests are intersections of the profiles for single vertices. A first-row
predicate allows a check to be split into disjoint intervals of masks.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine

/-- The profile of tests disjoint from the lowest `n` bits of a row. -/
def profile (ts : List Test) (s : ℕ) : ℕ → ℕ
  | 0 => misses ts 0
  | n + 1 =>
    if s.testBit n then profile ts s n &&& misses ts (2 ^ n) else profile ts s n

/-- Independent rows of sizes in `[lo, k)`, with profiles computed one vertex at a time. -/
def choices (r : Array ℕ) (k lo : ℕ) :=
  let ts := tests r k
  (ts.filter (fun t => decide (lo ≤ t.1))).map fun t =>
    OptionRow.mk t.2 t.1 (profile ts t.2 r.size)

/-- The key `size * 2 ^ n + code`, ordering by size then mask for `n`-bit masks. -/
def index (n : ℕ) (a : OptionRow) : ℕ := a.size * 2 ^ n + a.code

/-- Verify nondecreasing sizes and strictly increasing keys from given lower bounds. -/
def inOrder (n : ℕ) : ℕ → ℕ → List OptionRow → Bool
  | _, _, [] => true
  | s, b, a :: xs =>
    decide (s ≤ a.size ∧ b ≤ index n a) && inOrder n a.size (index n a + 1) xs

/-- On a size-ordered list retain the rows within the bound missing no test at capacity. -/
def prune (bound cap : ℕ) : List OptionRow → List OptionRow
  | [] => []
  | a :: xs =>
    if Nat.ble a.size bound then
      if Nat.beq (a.miss &&& cap) 0 then a :: prune bound cap xs else prune bound cap xs
    else []

/-- Check the suffix starting at each row up to the first size over the limit. -/
def scan (limit : ℕ) (go : OptionRow → List OptionRow → Bool) : List OptionRow → Bool
  | [] => true
  | a :: xs =>
    if Nat.ble a.size limit then go a (a :: xs) && scan limit go xs else true

/-- Search sorted extensions with the given number of remaining rows, candidates, budget,
previously chosen rows, capacity masks, and restriction on the next row. -/
def search (post : List ℕ → Bool) (lo : ℕ) :
    ℕ → List OptionRow → ℕ → List ℕ → (ℕ → ℕ) → (ℕ → Bool) → Bool
  | 0, _, _, taken, _, _ => post taken
  | d + 1, os, room, taken, cap, first =>
    scan (room / (d + 1)) (fun a tail =>
      !first a.code || search post lo d tail (room - a.size) (a.code :: taken)
        (extendSlack cap a.miss) (fun _ => true))
      (prune (room - d * lo) (cap 0) os)

/-- Check a half-open interval of first-row masks. -/
def batch (r : Array ℕ) (k d lo room : ℕ) (post : List ℕ → Bool) (l u : ℕ) :=
  search post lo d (choices r k lo) room [] (slackMask (tests r k) k [])
    (fun s => decide (l ≤ s ∧ s < u))

/-- For every mask `s` in `[l, u)` there are endpoints `i ≤ s < j` for which the batch check
over `[i, j)` succeeds. -/
def CoveredRange (r : Array ℕ) (k d lo room : ℕ) (post : List ℕ → Bool) (l u : ℕ) : Prop :=
  ∀ s, l ≤ s → s < u → ∃ i j, i ≤ s ∧ s < j ∧ batch r k d lo room post i j = true

/-- The candidates pass the order check and each first mask in `[0, 2 ^ r.size)` belongs to
some interval on which the batch check succeeds. -/
def Complete (r : Array ℕ) (k d lo room : ℕ) (post : List ℕ → Bool) : Prop :=
  inOrder r.size 0 0 (choices r k lo) = true ∧
  CoveredRange r k d lo room post 0 (2 ^ r.size)

variable {r : Array ℕ} {k d lo room : ℕ} {post : List ℕ → Bool} {i j l : ℕ}

/-- If the batch check succeeds on `[i, j)`, each mask in that interval lies in a successful
batch, namely the interval itself. -/
theorem CoveredRange.single (h : batch r k d lo room post i j = true) :
    CoveredRange r k d lo room post i j :=
  fun _ hs ht => ⟨i, j, hs, ht, h⟩

/-- If each mask in `[i, j)` and each mask in `[j, l)` belongs to some successful batch, the
same holds for each mask in `[i, l)`. -/
theorem CoveredRange.join (j : ℕ) (h : CoveredRange r k d lo room post i j)
    (h' : CoveredRange r k d lo room post j l) : CoveredRange r k d lo room post i l := by
  intro s hi hl
  rcases lt_or_ge s j with hj | hj
  · exact h s hi hj
  · exact h' s hj hl

private theorem profile_eq (ts : List Test) (s n : ℕ) :
    profile ts s n = misses ts (s % 2 ^ n) := by
  induction n with
  | zero => simp [profile, Nat.mod_one]
  | succ n ih =>
    rw [profile, ih, low_succ]
    split
    · unfold misses
      rw [(bits_map₂ ..).2]
      congr 1
      funext t
      apply Bool.eq_iff_iff.mpr
      simp only [missed, Bool.and_eq_true, beq_iff_eq, Nat.and_or_distrib_right]
      constructor
      · rintro ⟨h₁, h₂⟩
        simp [h₁, h₂]
      · intro h
        exact ⟨Nat.eq_zero_of_le_zero (Nat.le_trans Nat.left_le_or (le_of_eq h)),
          Nat.eq_zero_of_le_zero (Nat.le_trans Nat.right_le_or (le_of_eq h))⟩
    · simp

private def Sorted (n : ℕ) (xs : List OptionRow) : Prop :=
  xs.Pairwise fun a b => a.size ≤ b.size ∧ index n a < index n b

private theorem sorted_of_check {n s b : ℕ} {xs : List OptionRow}
    (h : inOrder n s b xs = true) :
    Sorted n xs ∧ ∀ a ∈ xs, s ≤ a.size ∧ b ≤ index n a := by
  induction xs generalizing s b with
  | nil => simp [Sorted]
  | cons a xs ih =>
    rw [inOrder, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hs, ha⟩ := ih h.2
    refine ⟨List.pairwise_cons.mpr ⟨ha, hs⟩, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact h.1
    · obtain ⟨h₁, h₂⟩ := ha u hu
      exact ⟨h.1.1.trans h₁, h.1.2.trans (Nat.le_of_succ_le h₂)⟩

private theorem prune_correct {n : ℕ} {xs : List OptionRow}
    (h : Sorted n xs) (bound cap : ℕ) :
    Sorted n (prune bound cap xs) ∧
    ∀ a ∈ xs, a.size ≤ bound → a.miss &&& cap = 0 → a ∈ prune bound cap xs := by
  have sub (ys : List OptionRow) : (prune bound cap ys).Sublist ys := by
    induction ys with
    | nil => exact List.Sublist.refl _
    | cons x ys ih =>
      rw [prune]
      split
      · split
        · exact ih.cons_cons _
        · exact ih.cons _
      · exact List.nil_sublist _
  refine ⟨List.Pairwise.sublist (sub xs) h, ?_⟩
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.pairwise_cons.mp h
    intro a ha hsize hcap
    have hb : x.size ≤ bound := by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hsize
      · exact (hx a ha).1.trans hsize
    rw [prune, ite_eq_left (Nat.ble_eq.mpr hb)]
    rcases List.mem_cons.mp ha with rfl | ha
    · simp [hcap]
    · have hi := ih hs a ha hsize hcap
      split <;> simp [hi]

private theorem scan_correct {n limit : ℕ} {xs : List OptionRow}
    {go : OptionRow → List OptionRow → Bool} {a : OptionRow}
    (h : Sorted n xs) (ok : scan limit go xs = true) (ha : a ∈ xs) (hl : a.size ≤ limit) :
    ∃ tail, Sorted n tail ∧ go a tail = true ∧
      ∀ b ∈ xs, index n a ≤ index n b → b ∈ tail := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.pairwise_cons.mp h
    have hb : x.size ≤ limit := by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hl
      · exact (hx a ha).1.trans hl
    rw [scan, ite_eq_left (Nat.ble_eq.mpr hb), Bool.and_eq_true] at ok
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, h, ok.1, fun _ hb _ => hb⟩
    obtain ⟨tail, ht, hv, hm⟩ := ih hs ok.2 ha
    refine ⟨tail, ht, hv, ?_⟩
    have hlt := (hx a ha).2
    intro b hmem hi
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact False.elim (hlt.not_ge hi)
    · exact hm b hmem hi

private def tag (ts : List Test) (t : Test) : OptionRow := ⟨t.2, t.1, misses ts t.2⟩

private theorem search_sound {ts todo : List Test} {taken : List ℕ} {xs : List OptionRow}
    {n : ℕ} {first : ℕ → Bool}
    (ok : search post lo todo.length xs room taken (slackMask ts k taken) first = true)
    (hs : Sorted n xs) (rows : ∀ a ∈ todo, tag ts a ∈ xs)
    (mem : ∀ t ∈ todo, lo ≤ t.1 ∧ t.2 % 2 ^ n = t.2)
    (sort : todo.Pairwise fun a b => index n (tag ts a) ≤ index n (tag ts b))
    (budget : (todo.map Prod.fst).sum ≤ room)
    (adm : Admissible ts k ((todo.map Prod.snd).reverse ++ taken))
    (hf : ∀ t l, todo = t :: l → first t.2 = true) :
    post ((todo.map Prod.snd).reverse ++ taken) = true := by
  induction todo generalizing room taken xs first with
  | nil => exact ok
  | cons t todo ih =>
    obtain ⟨hp, keep⟩ := prune_correct hs (room - todo.length * lo) (slackMask ts k taken 0)
    have live (u : Test) (hu : u ∈ t :: todo) :
        tag ts u ∈ prune (room - todo.length * lo) (slackMask ts k taken 0) xs := by
      apply keep _ (rows u hu)
      · have bound := (member_budget hu (fun a ha => (mem a ha).1)).trans budget
        simp only [List.length_cons, Nat.add_sub_cancel] at bound
        change u.1 ≤ _
        omega
      · rw [Nat.and_comm]
        apply slack_ok (ts := ts) (k := k) (a := u.2) (taken := taken)
        intro z hz
        have h := adm z hz
        simp only [List.countP_append, List.countP_reverse] at h
        simp only [List.countP_cons]
        split
        · rename_i hmiss
          have hcount := List.countP_pos_iff.mpr ⟨u.2, List.mem_map.mpr ⟨u, hu, rfl⟩, hmiss⟩
          omega
        · omega
    obtain ⟨hmin, hsort⟩ := List.pairwise_cons.mp sort
    have hsize : ∀ b ∈ t :: todo, t.1 ≤ b.1 := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact le_rfl
      by_contra! hlt
      have hsmall : b.2 < 2 ^ n := by
        rw [← (mem b (List.mem_cons_of_mem _ hb)).2]
        exact Nat.mod_lt _ (Nat.two_pow_pos _)
      have hmul := Nat.mul_le_mul_right (2 ^ n) hlt
      rw [Nat.succ_mul] at hmul
      have h := hmin b hb
      unfold index tag at h
      simp only at h
      omega
    have hlim : (tag ts t).size ≤ room / (todo.length + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
      exact (length_budget _ _ hsize).trans budget
    rw [List.length_cons, search] at ok
    obtain ⟨tail, htail, hn, hsub⟩ :=
      scan_correct hp ok (live t List.mem_cons_self) hlim
    simp only [tag, hf t todo rfl, Bool.not_true, Bool.false_or, ← slack_cons] at hn
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append] at adm ⊢
    refine ih hn htail (fun b hb => hsub _ (live b (List.mem_cons_of_mem _ hb)) (hmin b hb))
      (fun b hb => mem _ (List.mem_cons_of_mem _ hb)) hsort ?_ adm (by simp)
    simp only [List.map_cons, List.sum_cons] at budget
    omega

/-- In a finite triangle-free graph, let a degree-`d` root have core labeled by `r` and rows of
sizes in `[lo, k)` totaling at most `room`. Suppose every independent core set together with
the neighbors of the root missing it has size at most `k`. If the candidates pass the order
check and each first mask in `[0, 2 ^ r.size)` lies in some successful batch, then there exists
a list of row masks satisfying `post` that yields a labeling of the whole graph when glued to
`r`. -/
theorem Complete.realize {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : Complete r k d lo room post)
    (ht : G.CliqueFree 3) (v : V) (hd : G.degree v = d)
    (L : Labels G (Gᶜ.neighborFinset v) r)
    (sizes : ∀ x ∈ G.neighborFinset v, let s := (Gᶜ.neighborFinset v).filter (G.Adj x)
      lo ≤ s.card ∧ s.card < k)
    (budget : ∑ x ∈ G.neighborFinset v, ((Gᶜ.neighborFinset v).filter (G.Adj x)).card ≤ room)
    (cut : ∀ s ⊆ Gᶜ.neighborFinset v, G.IsIndepSet s →
      s.card + ((G.neighborFinset v).filter (fun x => ∀ y ∈ s, ¬ G.Adj x y)).card ≤ k) :
    ∃ keys, post keys = true ∧ Nonempty (Labels G Finset.univ (glue r keys)) := by
  let ts := tests r k
  refine ordered_graph ht v L k lo room post (fun a => index r.size (tag ts a)) ?_
    sizes budget cut
  intro todo len mem sort sum adm
  have rows (u : Test) (hu : u ∈ todo) : tag ts u ∈ choices r k lo := by
    obtain ⟨hm, hlo, he⟩ := mem u hu
    apply List.mem_map.mpr
    refine ⟨u, List.mem_filter.mpr ⟨hm, decide_eq_true hlo⟩, ?_⟩
    rw [profile_eq, he]
    rfl
  have first : ∃ s < 2 ^ r.size, ∀ t l, todo = t :: l → t.2 = s := by
    cases todo with
    | nil => exact ⟨0, Nat.two_pow_pos _, by simp⟩
    | cons t l =>
      refine ⟨t.2, ?_, by simp⟩
      rw [← (mem t List.mem_cons_self).2.2]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨s, hs, he⟩ := first
  obtain ⟨x, y, hx, hy, ok⟩ := h.2 s (Nat.zero_le _) hs
  unfold batch at ok
  rw [← hd, ← len] at ok
  have hh := search_sound (todo := todo) ok (sorted_of_check h.1).1 rows
    (fun t ht' => (mem t ht').2) sort sum (by simpa using adm)
    (fun t l heq => decide_eq_true (by rw [he t l heq]; exact ⟨hx, hy⟩))
  simpa using hh

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
