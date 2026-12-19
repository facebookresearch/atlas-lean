/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Random.KargerMinCut
public import Cslib.Probability.PMF

/-!
# The Karger–Stein FastCut recursion

D. R. Karger and C. Stein, *A New Approach to the Minimum Cut Problem*, JACM 43(4), 1996,
[Section 4, Figure 6 and Lemma 4.1](https://people.csail.mit.edu/karger/Papers/contract.pdf).
The base case is `n < 7`, as in recurrence (2) in the proof of Lemma 4.3. Figure 6 prints a
cutoff of fewer than six vertices, but at `n = 6` the target `⌈1 + 6 / √2⌉` is six, so that
recursive call would not shrink the graph. At `n ≥ 7`, two independent branches each contract
to `⌈1 + n / √2⌉` vertices and recurse. We retain a cut of the original graph, rather than just
its value, and choose the first cut in case of a tie.

An edge of positive integer weight `w` is represented by `w` occurrences in the edge list
(zero weight means no occurrences). Uniformity over occurrences gives selection probability
`w / totalWeight`. Endpoint pairs are stored with an orientation; to get the probability for
an undirected pair, add the masses of its two orientations. Contraction retains multiplicity
and removes loops. No arbitrary real weights, efficient sampler, success-rate bound or
running-time analysis are modeled here.

The probability law is defined for any valid input state. On an edge-empty state it separates
the first vertex from the rest, or returns the all-false coloring if there are no vertices.
With at least two input vertices, every supported coloring is a cut, and an edge-empty input
returns a zero-weight cut. A disconnected input can run out of edges before reaching a target.
If every input cut has positive weight, in particular for connected positive-weight inputs,
the contraction phase reaches its exact target.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Karger

open scoped BigOperators ENNReal

universe u

variable {V : Type u} [DecidableEq V]

/-- For an input of `n` vertices, the recursive target is the natural-number ceiling
$\lceil 1 + n/\sqrt{2}\rceil$. -/
noncomputable def fastCutTarget (n : ℕ) : ℕ := ⌈1 + (n : ℝ) / Real.sqrt 2⌉₊

/-- At seven or more vertices, the recursive target is at least two and strictly smaller
than the number of input vertices. -/
theorem fastCutTarget_bounds {n : ℕ} (hn : 7 ≤ n) : 2 ≤ fastCutTarget n ∧ fastCutTarget n < n := by
  have hroot : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hn' : (7 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · apply Nat.add_one_le_ceil_iff.2
    have : (0 : ℝ) < (n : ℝ) / Real.sqrt 2 := div_pos (by linarith) hroot
    linarith
  · have hr : (7 / 5 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hd : (n : ℝ) / Real.sqrt 2 ≤ (n : ℝ) / (7 / 5) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hr
    have ht : fastCutTarget n ≤ n - 1 := by
      apply Nat.ceil_le.2
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      linarith
    omega

/-- Draw a uniformly random position from a nonempty edge list and return the endpoint pair
stored there. Each occurrence counts separately, so repeated pairs are more likely to be drawn
than pairs that occur only once. -/
noncomputable def drawEdge (edges : List (V × V)) (h : 0 < edges.length) : PMF (V × V) :=
  letI : Nonempty (Fin edges.length) := ⟨⟨0, h⟩⟩
  (Cslib.Probability.PMF.uniformOfFintype (Fin edges.length)).map edges.get

omit [DecidableEq V] in
private theorem sum_edge_occurrences [DecidableEq V] (edges : List (V × V)) (e : V × V)
    (w : ℝ≥0∞) :
    (∑ i : Fin edges.length, if e = edges.get i then w else 0) = (edges.count e : ℝ≥0∞) * w := by
  induction edges with
  | nil => simp
  | cons a edges ih =>
      change (∑ i : Fin (edges.length + 1), if e = (a :: edges).get i then w else 0) = _
      rw [Fin.sum_univ_succ]
      change (if e = a then w else 0) + (∑ i : Fin edges.length, if e = edges.get i then w else 0) =
        ((a :: edges).count e : ℝ≥0∞) * w
      rw [ih, List.count_cons, Nat.cast_add, add_mul]
      by_cases h : e = a
      · subst a
        simp [add_comm]
      · simp [h, Ne.symm h]

/-- The chance of drawing an endpoint pair is its multiplicity divided by the number of edge
occurrences. In the integer-weight encoding this is proportional to its weight. -/
theorem drawEdge_apply (edges : List (V × V)) (h : 0 < edges.length) (e : V × V) :
    drawEdge edges h e = (edges.count e : ℝ≥0∞) / edges.length := by
  let : Nonempty (Fin edges.length) := ⟨⟨0, h⟩⟩
  rw [drawEdge, PMF.map_apply, tsum_fintype]
  simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [sum_edge_occurrences, ENNReal.div_eq_inv_mul, mul_comm]

omit [DecidableEq V] in
private theorem drawEdge_mem {edges : List (V × V)} {h : 0 < edges.length} {e : V × V}
    (he : e ∈ (drawEdge edges h).support) : e ∈ edges := by
  obtain ⟨i, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  exact List.get_mem _ _

/-- Given a maximum number of steps `fuel` and a state, contract one uniformly chosen edge
occurrence per step, stopping early if no edges remain. For any input state, the second
component of each outcome is the composition of the endpoint renamings in contraction order,
or the identity if no step occurs. For a valid input state, this map sends each vertex in the
input vertex list to its surviving super-vertex in the output state. -/
noncomputable def contractSteps : ℕ → State V → PMF (State V × (V → V))
  | 0, st => PMF.pure (st, id)
  | fuel + 1, st =>
      if h : 0 < st.edges.length then
        (drawEdge st.edges h).bind fun e =>
          (contractSteps fuel (contract st e)).map fun (s, f) => (s, f ∘ rename e.2 e.1)
      else PMF.pure (st, id)

/-- Contract `st.verts.length - target` times, or until the edge list is empty. -/
noncomputable def contractTo (target : ℕ) (st : State V) : PMF (State V × (V → V)) :=
  contractSteps (st.verts.length - target) st

private theorem isCut_rename {st : State V} (hv : st.Valid) {e : V × V} {X : V → Bool}
    (hx : IsCut (contract st e) X) : IsCut st (X ∘ rename e.2 e.1) := by
  obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := hx
  change a ∈ st.verts.erase e.2 at ha
  change b ∈ st.verts.erase e.2 at hb
  rw [hv.1.mem_erase_iff] at ha hb
  exact ⟨⟨a, ha.2, by simpa [Function.comp_def, rename, ha.1] using ha'⟩,
    ⟨b, hb.2, by simpa [Function.comp_def, rename, hb.1] using hb'⟩⟩

private theorem contractSteps_spec (fuel : ℕ) (st : State V) (hv : st.Valid)
    (hf : fuel ≤ st.verts.length) (o : State V × (V → V))
    (ho : o ∈ (contractSteps fuel st).support) :
    o.1.Valid ∧
    st.verts.length - fuel ≤ o.1.verts.length ∧ o.1.verts.length ≤ st.verts.length ∧
    (o.1.verts.length = st.verts.length - fuel ∨ o.1.edges = []) ∧
    (0 < fuel → st.edges ≠ [] → o.1.verts.length < st.verts.length) ∧
    (∀ X, IsCut o.1 X →
      IsCut st (X ∘ o.2) ∧ cutSize st.edges (X ∘ o.2) = cutSize o.1.edges X) := by
  induction fuel generalizing st o with
  | zero =>
      rw [contractSteps, PMF.mem_support_pure_iff] at ho
      subst o
      exact ⟨hv, by simp, le_rfl, Or.inl (by simp), by simp, fun X hx => ⟨hx, rfl⟩⟩
  | succ fuel ih =>
      rw [contractSteps] at ho
      split at ho
      next he =>
        obtain ⟨e, he', ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
        obtain ⟨⟨s, f⟩, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
        obtain ⟨hvc, hlen⟩ := valid_contract hv (drawEdge_mem he')
        obtain ⟨hsv, hlo, hhi, hstop, -, hlift⟩ :=
          ih _ hvc (by omega) _ hs
        rw [hlen, Nat.sub_sub, Nat.add_comm 1 fuel] at hlo hstop
        rw [hlen] at hhi
        refine ⟨hsv, hlo, hhi.trans (Nat.sub_le _ _), hstop, ?_, ?_⟩
        · intro _ _
          exact hhi.trans_lt (Nat.sub_lt ((Nat.zero_lt_succ fuel).trans_le hf) (by decide))
        · intro X hx
          obtain ⟨hc, hsize⟩ := hlift X hx
          exact ⟨isCut_rename hv hc, (cutSize_contract st e (X ∘ f)).symm.trans hsize⟩
      next he =>
        rw [PMF.mem_support_pure_iff] at ho
        subst o
        have hz : st.edges = [] := List.eq_nil_of_length_eq_zero (by omega)
        exact ⟨hv, Nat.sub_le _ _, le_rfl, Or.inr hz, by simp [hz], fun X hx => ⟨hx, rfl⟩⟩

/-- Let the input multigraph be valid and the target no larger than its vertex count. In every
outcome in the support of `contractTo`, the output state is valid and has at least the target
number of vertices. It either has exactly that many vertices or has no edges. If the input has an
edge and the target is strictly smaller than its vertex count, the output has fewer vertices than
the input. The accompanying vertex map lifts every output cut to an input cut of the same weight. -/
theorem contractTo_spec {target : ℕ} {st : State V} (hv : st.Valid)
    (ht : target ≤ st.verts.length) {o : State V × (V → V)}
    (ho : o ∈ (contractTo target st).support) :
    o.1.Valid ∧ target ≤ o.1.verts.length ∧
    (o.1.verts.length = target ∨ o.1.edges = []) ∧
    (target < st.verts.length → st.edges ≠ [] → o.1.verts.length < st.verts.length) ∧
    (∀ X, IsCut o.1 X →
      IsCut st (X ∘ o.2) ∧ cutSize st.edges (X ∘ o.2) = cutSize o.1.edges X) := by
  have h := contractSteps_spec _ st hv (Nat.sub_le _ _) o ho
  rw [Nat.sub_sub_self ht] at h
  exact ⟨h.1, h.2.1, h.2.2.2.1, fun hlt => h.2.2.2.2.1 (Nat.sub_pos_of_lt hlt), h.2.2.2.2.2⟩

/-- The terminal coloring is all false when the vertex list is empty. For a singleton list it
selects only the sole vertex; with at least two vertices it separates the first vertex from the
rest in a valid state. FastCut uses this coloring at two vertices or when no edges remain,
including on empty and singleton states, where it is not a cut. -/
def terminalCut (st : State V) (v : V) : Bool := decide (some v = st.verts.head?)

/-- The terminal singleton is a cut whenever the valid state has at least two vertices. -/
theorem isCut_terminalCut {st : State V} (hv : st.Valid) (hn : 2 ≤ st.verts.length) :
    IsCut st (terminalCut st) := by
  cases hvs : st.verts with
  | nil => simp [hvs] at hn
  | cons a vs =>
      cases vs with
      | nil => simp [hvs] at hn
      | cons b vs =>
          have hnd := hv.1
          rw [hvs, List.nodup_cons] at hnd
          have hab : b ≠ a := by
            intro h
            exact hnd.1 (h ▸ List.mem_cons_self)
          exact ⟨⟨a, by simp [hvs], by simp [terminalCut, hvs]⟩,
            ⟨b, by simp [hvs], by simp [terminalCut, hvs, hab]⟩⟩

/-- In a valid state with exactly two vertices, the terminal singleton cut crosses every
remaining edge occurrence, so its weight equals the number of those occurrences. -/
theorem cutSize_terminalCut_of_two {st : State V} (hv : st.Valid) (hn : st.verts.length = 2) :
    cutSize st.edges (terminalCut st) = st.edges.length := by
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hn
  apply congrArg List.length
  apply List.filter_eq_self.2
  intro e he
  obtain ⟨ha, hb, hne⟩ := hv.2 e he
  have hnd : a ≠ b := by simpa [hab] using hv.1
  simp only [hab, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp_all [terminalCut, Ne.symm hnd]

/-- Suppose the input multigraph is valid, every input cut has positive weight, and the target
is between two and the input vertex count, inclusive. Then every outcome in the support of
`contractTo` has exactly the target number of vertices: stopping with no edges before reaching
the target would lift a zero-weight cut to the input. -/
theorem contractTo_reaches_target {st : State V} (hv : st.Valid)
    (hpos : ∀ X, IsCut st X → 0 < cutSize st.edges X) {target : ℕ}
    (h₂ : 2 ≤ target) (ht : target ≤ st.verts.length) {o : State V × (V → V)}
    (ho : o ∈ (contractTo target st).support) : o.1.verts.length = target := by
  obtain ⟨hvo, hlo, hstop, -, hlift⟩ := contractTo_spec hv ht ho
  rcases hstop with h | he
  · exact h
  · obtain ⟨hcut, hw⟩ := hlift _ (isCut_terminalCut hvo (h₂.trans hlo))
    have hp := hpos _ hcut
    change 0 < cutSize st.edges (terminalCut o.1 ∘ o.2) at hp
    rw [hw, he] at hp
    simp [cutSize] at hp

omit [DecidableEq V] in
/-- Select the lighter cut of the input graph, returning the left cut on a tie. -/
def lighterCut (st : State V) (X Y : V → Bool) : V → Bool :=
  if cutSize st.edges X ≤ cutSize st.edges Y then X else Y

omit [DecidableEq V] in
/-- The selected cut has the smaller of the two input weights. -/
theorem cutSize_lighterCut (st : State V) (X Y : V → Bool) :
    cutSize st.edges (lighterCut st X Y) = min (cutSize st.edges X) (cutSize st.edges Y) := by
  unfold lighterCut
  split
  · rw [min_eq_left ‹_›]
  · rw [min_eq_right (le_of_not_ge ‹_›)]

omit [DecidableEq V] in
private theorem lighterCut_mem (st : State V) {S : Set (V → Bool)} {X Y : V → Bool}
    (hx : X ∈ S) (hy : Y ∈ S) : lighterCut st X Y ∈ S := by
  unfold lighterCut
  split <;> assumption

/-- **Karger–Stein FastCut.** This law is defined on valid multigraphs. If the input has at
least two vertices, every supported coloring is a cut of the input. If no edges remain, return
the terminal coloring immediately; otherwise, below seven vertices, contract to two (or until
edges run out) and lift the terminal cut. For seven or more vertices with edges, draw two
independent branches: each contracts to `fastCutTarget` (or until edges run out), recurses, and
lifts its cut. Return the lighter cut of the original graph, or the left branch's cut if the
weights are equal. -/
noncomputable def fastCut (st : State V) (hv : st.Valid) : PMF (V → Bool) :=
  if _he : st.edges = [] then PMF.pure (terminalCut st)
  else if hsmall : st.verts.length < 7 then
    (contractTo 2 st).map fun (s, f) => terminalCut s ∘ f
  else
    have ht := fastCutTarget_bounds (Nat.le_of_not_gt hsmall)
    let branch := (contractTo (fastCutTarget st.verts.length) st).bindOnSupport fun o ho =>
      have hs := contractTo_spec hv ht.2.le ho
      (fastCut o.1 hs.1).map fun X => X ∘ o.2
    let paired := branch.bind fun X => branch.bind fun Y => PMF.pure (X, Y)
    paired.map fun (X, Y) => lighterCut st X Y
termination_by st.verts.length
decreasing_by exact hs.2.2.2.1 ht.2 _he

/-- If a valid input has at least two vertices, every coloring in the support of FastCut is
a genuine cut of the original graph. -/
theorem isCut_of_mem_fastCut {st : State V} (hv : st.Valid) (hn : 2 ≤ st.verts.length)
    {X : V → Bool} (hx : X ∈ (fastCut st hv).support) : IsCut st X := by
  rw [fastCut.eq_def] at hx
  split at hx
  · rw [PMF.mem_support_pure_iff] at hx
    exact hx ▸ isCut_terminalCut hv hn
  next he =>
    split at hx
    · obtain ⟨⟨s, f⟩, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      have h := contractTo_spec hv hn hs
      exact (h.2.2.2.2 _ (isCut_terminalCut h.1 h.2.1)).1
    next hsmall =>
      have ht := fastCutTarget_bounds (Nat.le_of_not_gt hsmall)
      obtain ⟨⟨Y, Z⟩, hyz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hyz
      obtain ⟨Y', hy, Z', hz, rfl, rfl⟩ := hyz
      let branch := (contractTo (fastCutTarget st.verts.length) st).bindOnSupport fun o ho =>
        have hs := contractTo_spec hv ht.2.le ho
        (fastCut o.1 hs.1).map fun X => X ∘ o.2
      have hcut (W : V → Bool) (hw : W ∈ branch.support) : IsCut st W := by
        obtain ⟨o, ho, hw⟩ := (PMF.mem_support_bindOnSupport_iff _ _).mp hw
        have hs := contractTo_spec hv ht.2.le ho
        have hlt := hs.2.2.2.1 ht.2 he
        obtain ⟨U, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
        exact (hs.2.2.2.2 _ (isCut_of_mem_fastCut hs.1 (ht.1.trans hs.2.1) hu)).1
      exact lighterCut_mem (S := {W | IsCut st W}) st (hcut _ hy) (hcut _ hz)
termination_by st.verts.length
decreasing_by assumption

/-- For a valid input with at least two vertices and minimum cut weight `k`, every coloring
in the support of FastCut has weight at least `k`. -/
theorem minCut_le_of_mem_fastCut {st : State V} (hv : st.Valid) (hn : 2 ≤ st.verts.length)
    {k : ℕ} (hk : IsMinCut st k) {X : V → Bool} (hx : X ∈ (fastCut st hv).support) :
    k ≤ cutSize st.edges X := hk.2 X (isCut_of_mem_fastCut hv hn hx)

end Cslib.Algorithms.Lean.Karger
