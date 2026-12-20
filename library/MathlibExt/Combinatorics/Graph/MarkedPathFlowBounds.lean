/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Graph.MarkedPathFlow
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Linarith

/-!
# Sharp bounds for paths meeting marked arcs

Deleting the marked labels leaves precisely the paths that avoid them. Redirecting their
heads to a fresh sink records the prefix of each marked path up to and including its first
marked arc. These are different networks: in the second, the old sink is an ordinary vertex.

Both bounds hold for every decomposition. The paths that avoid the marked labels carry a
feasible flow of the deletion network, so the marked weight is at least the source outflow
minus its maximum flow. Cutting each marked path just after its first marked arc gives a
feasible flow of the redirected network, so the marked weight is at most its maximum flow.

Both bounds are attained, through a two-layer copy of the network. A maximum flow goes on
the low layer, the rest of the load on the high layer, and one bypass arc from the low to
the high copy of the source carries the remaining source outflow. For the upper bound the
maximum flow is one of the redirected network, and the low copy of each marked arc enters
the high layer. For the lower bound it is one of the deletion network, extended by zero,
and every low copy stays in the low layer. A path decomposition of the layered load
(`exists_terminalPath_decomposition`) projects to a decomposition of the original load. In
the first case every path that avoids the bypass crosses to the high layer along a marked
arc, so the marked weight is at least the source outflow minus the bypass load. In the
second case every path ending at the low copy of the sink uses only arcs of positive
deletion-network flow, so it avoids the marked labels, and these paths carry the maximum
avoiding flow. The attainable weights are convex (`convex_attainableMarkedWeights`), so
they fill the interval between the two attained values.

Source: H. Zheng, C. Ma and C. Kingsford, *Deriving ranges of optimal estimated transcript
expression due to nonidentifiability*, Journal of Computational Biology 29(2):121–139
(2022), §2.4.1, Theorem 1, proved there through Theorems 3 (Diff-Flow) and 4 (Split-Flow),
<https://doi.org/10.1089/cmb.2021.0444>. The two bounds follow those proofs; the two-layer
construction for attaining them is derived here.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Graph.ArcNetwork

section

variable {V E : Type*}

/-! ### A two-layer network

The low copy of an arc `e` leaves layer `false` and enters layer `lam e`; the high copy of `e`
stays in layer `true`; one bypass arc joins the two copies of the source. -/

-- Tails in the two-layer network.
private def lTail (tail : E → V) (s : V) : E ⊕ E ⊕ Unit → V × Bool
  | .inl e => (tail e, false)
  | .inr (.inl e) => (tail e, true)
  | .inr (.inr _) => (s, false)

-- Heads in the two-layer network.
private def lHead (head : E → V) (lam : E → Bool) (s : V) : E ⊕ E ⊕ Unit → V × Bool
  | .inl e => (head e, lam e)
  | .inr (.inl e) => (head e, true)
  | .inr (.inr _) => (s, true)

-- A load on the two-layer network: `a` on low copies, `b` on high copies, `β` on the bypass.
private def lFlow (a b : E → ℝ) (β : ℝ) : E ⊕ E ⊕ Unit → ℝ
  | .inl e => a e
  | .inr (.inl e) => b e
  | .inr (.inr _) => β

-- The original arc of a copy; the bypass has none.
private def lArc : E ⊕ E ⊕ Unit → Option E
  | .inl e => some e
  | .inr (.inl e) => some e
  | .inr (.inr _) => none

-- A strict rank on the two-layer network.
private def lRank (rank : V → ℕ) (u : V × Bool) : ℕ := 2 * rank u.1 + if u.2 then 1 else 0

-- The rank increases strictly along every arc of the two-layer network.
private theorem lRank_lt {tail head : E → V} (rank : V → ℕ)
    (hr : ∀ e, rank (tail e) < rank (head e)) (lam : E → Bool) (s : V) :
    ∀ a, lRank rank (lTail tail s a) < lRank rank (lHead head lam s a)
  | .inl e => by
    have := hr e
    cases lam e <;> simp only [lRank, lTail, lHead] <;> simp <;> omega
  | .inr (.inl e) => by
    have := hr e
    simp only [lRank, lTail, lHead]
    simp
    omega
  | .inr (.inr _) => by simp [lRank, lTail, lHead]

-- No arc enters the low copy of the source.
private theorem lHead_ne_source {head : E → V} {s : V} (hs : ∀ e, head e ≠ s) (lam : E → Bool) :
    ∀ a, lHead head lam s a ≠ (s, false)
  | .inl e => fun h => hs e (congrArg Prod.fst h)
  | .inr (.inl e) => fun h => hs e (congrArg Prod.fst h)
  | .inr (.inr _) => fun h => by simp [lHead] at h

-- No arc leaves either copy of the sink.
private theorem lTail_ne_sink {tail : E → V} {s t : V} (ht : ∀ e, tail e ≠ t) (hst : s ≠ t)
    (c : Bool) : ∀ a, lTail tail s a ≠ (t, c)
  | .inl e => fun h => ht e (congrArg Prod.fst h)
  | .inr (.inl e) => fun h => ht e (congrArg Prod.fst h)
  | .inr (.inr _) => fun h => hst (congrArg Prod.fst h)

-- A walk in the two-layer network projects to a walk in the original network.
private theorem lWalk_proj {tail head : E → V} {lam : E → Bool} {s : V} :
    ∀ (W : List (E ⊕ E ⊕ Unit)) (o d : V × Bool),
      IsArcWalk (lTail tail s) (lHead head lam s) o d W →
        IsArcWalk tail head o.1 d.1 (W.filterMap lArc)
  | [], o, d, hw => by
    have hod : o = d := hw.1 rfl
    subst hod
    exact walk_nil
  | a :: W, o, d, hw => by
    obtain ⟨hta, hrest⟩ := walk_cons_pair hw
    have ih := lWalk_proj W _ d hrest
    rcases a with e | e | u
    · rw [← hta]
      exact walk_cons_mk rfl ih
    · rw [← hta]
      exact walk_cons_mk rfl ih
    · rw [← hta]
      exact ih

-- The arcs of a walk ending in layer `false` are low copies.
private theorem lWalk_low {tail head : E → V} {lam : E → Bool} {s : V} :
    ∀ (W : List (E ⊕ E ⊕ Unit)) (o : V × Bool) (v : V),
      IsArcWalk (lTail tail s) (lHead head lam s) o (v, false) W →
        ∀ a ∈ W, ∃ e, a = .inl e
  | [], _, _, _ => by simp
  | a :: W, o, v, hw => by
    obtain ⟨-, hrest⟩ := walk_cons_pair hw
    have ih := lWalk_low W _ v hrest
    have hlow : (lHead head lam s a).2 = false := by
      cases W with
      | nil =>
        have h := hrest.1 rfl
        rw [h]
      | cons a' W' =>
        obtain ⟨e', he'⟩ := ih a' List.mem_cons_self
        have h := arcWalk_tail_head hrest
        rw [he'] at h
        rw [← h]
        rfl
    intro a'' ha''
    rcases List.mem_cons.mp ha'' with rfl | hmem
    · rcases a'' with e | e | u
      · exact ⟨e, rfl⟩
      · simp [lHead] at hlow
      · simp [lHead] at hlow
    · exact ih a'' hmem

-- A walk from layer `false` to layer `true` that avoids the bypass uses the low copy of an
-- arc entering layer `true`.
private theorem lWalk_cross {tail head : E → V} {lam : E → Bool} {s : V} :
    ∀ (W : List (E ⊕ E ⊕ Unit)) (v w : V),
      IsArcWalk (lTail tail s) (lHead head lam s) (v, false) (w, true) W →
        (Sum.inr (Sum.inr ()) : E ⊕ E ⊕ Unit) ∉ W →
          ∃ e, lam e = true ∧ (Sum.inl e : E ⊕ E ⊕ Unit) ∈ W
  | [], v, w, hw, _ => by
    have h := hw.1 rfl
    simp at h
  | a :: W, v, w, hw, hb => by
    obtain ⟨hta, hrest⟩ := walk_cons_pair hw
    rcases a with e | e | u
    · by_cases hl : lam e = true
      · exact ⟨e, hl, List.mem_cons_self⟩
      · have hl' : lam e = false := by simpa using hl
        have hrest' : IsArcWalk (lTail tail s) (lHead head lam s) (head e, false) (w, true) W := by
          simpa [lHead, hl'] using hrest
        obtain ⟨e', he', hm⟩ :=
          lWalk_cross W (head e) w hrest' (fun h => hb (List.mem_cons_of_mem _ h))
        exact ⟨e', he', List.mem_cons_of_mem _ hm⟩
    · simp [lTail] at hta
    · exact absurd List.mem_cons_self hb

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-! ### Generic facts about arc flows -/

-- The balance at `v` written as a sum of signed indicators.
private theorem bal_eq (tail head : E → V) (f : E → ℝ) (v : V) :
    (incidenceMatrix tail head).mulVec f v =
      ∑ e, ((if head e = v then (1 : ℝ) else 0) - (if tail e = v then 1 else 0)) * f e := by
  simp only [Matrix.mulVec, dotProduct, incidenceMatrix]

-- With no arc entering `s`, the net outflow at `s` is the sum over arcs leaving `s`.
private theorem neg_bal_of_no_in {tail head : E → V} {s : V} (hs : ∀ e, head e ≠ s)
    (f : E → ℝ) :
    -((incidenceMatrix tail head).mulVec f s) = ∑ e, if tail e = s then f e else 0 := by
  rw [bal_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ite_eq_right (hs e)]
  split_ifs <;> ring

-- A feasible flow has value at most the maximum flow value.
private theorem value_le_maximumArcFlowValue {tail head : E → V} {cap : E → ℝ}
    (hc : ∀ e, 0 ≤ cap e) {s t : V} (hst : s ≠ t) {g : E → ℝ}
    (hg : IsArcFeasible tail head cap s t g) :
    -((incidenceMatrix tail head).mulVec g s) ≤ maximumArcFlowValue tail head cap s t :=
  (isGreatest_maximumArcFlowValue tail head cap hc s t hst).2 ⟨g, hg, rfl⟩

-- Some feasible flow attains the maximum flow value.
private theorem exists_maximum_flow {tail head : E → V} {cap : E → ℝ}
    (hc : ∀ e, 0 ≤ cap e) {s t : V} (hst : s ≠ t) :
    ∃ g, IsArcFeasible tail head cap s t g ∧
      -((incidenceMatrix tail head).mulVec g s) = maximumArcFlowValue tail head cap s t :=
  (isGreatest_maximumArcFlowValue tail head cap hc s t hst).1

-- A flow vanishing off `P` has the same balances on the subnetwork of arcs in `P`.
private theorem bal_subtype {tail head : E → V} (P : E → Prop) [DecidablePred P]
    (f : E → ℝ) (hf : ∀ e, ¬ P e → f e = 0) (v : V) :
    (incidenceMatrix (fun e : {e // P e} => tail e.1) (fun e => head e.1)).mulVec
        (fun e => f e.1) v = (incidenceMatrix tail head).mulVec f v := by
  rw [bal_eq, bal_eq]
  rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp)
    (fun e => ((if head e = v then (1 : ℝ) else 0) - (if tail e = v then 1 else 0)) * f e)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs with h <;> simp_all

-- Each weight of a path in a family is at most the volume on any arc of that path.
private theorem le_edgeVolume_of_mem {A P : Type*} [Fintype P] [DecidableEq A]
    (edges : P → List A) {w : P → ℝ} (hw : ∀ i, 0 ≤ w i) {j : P} {a : A}
    (ha : a ∈ edges j) : w j ≤ edgeVolume edges w a := by
  unfold edgeVolume
  have h1 : (1 : ℝ) ≤ ((edges j).count a : ℝ) := by
    exact_mod_cast List.count_pos_iff.mpr ha
  calc w j = w j * 1 := (mul_one _).symm
    _ ≤ w j * ((edges j).count a : ℝ) := mul_le_mul_of_nonneg_left h1 (hw j)
    _ ≤ ∑ i, w i * ((edges i).count a : ℝ) :=
      Finset.single_le_sum (f := fun i => w i * ((edges i).count a : ℝ))
        (fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _)) (Finset.mem_univ j)

-- At a vertex with no entering arc, positive load on a leaving arc makes the balance negative.
private theorem bal_neg_of_no_in {tail head : E → V} {φ : E → ℝ} (hφ : ∀ e, 0 ≤ φ e) {o : V}
    (hin : ∀ e, head e ≠ o) {e : E} (he : tail e = o) (hpos : 0 < φ e) :
    (incidenceMatrix tail head).mulVec φ o < 0 := by
  rw [incidence_mulVec]
  have h1 : ∑ e ∈ Finset.univ.filter (fun e => head e = o), φ e = 0 :=
    Finset.sum_eq_zero fun e' he' => absurd (Finset.mem_filter.mp he').2 (hin e')
  have h2 : φ e ≤ ∑ e ∈ Finset.univ.filter (fun e => tail e = o), φ e :=
    Finset.single_le_sum (fun e' _ => hφ e') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
  linarith

-- At a vertex with no leaving arc, positive load on an entering arc makes the balance positive.
private theorem bal_pos_of_no_out {tail head : E → V} {φ : E → ℝ} (hφ : ∀ e, 0 ≤ φ e) {o : V}
    (hout : ∀ e, tail e ≠ o) {e : E} (he : head e = o) (hpos : 0 < φ e) :
    0 < (incidenceMatrix tail head).mulVec φ o := by
  rw [incidence_mulVec]
  have h1 : ∑ e ∈ Finset.univ.filter (fun e => tail e = o), φ e = 0 :=
    Finset.sum_eq_zero fun e' he' => absurd (Finset.mem_filter.mp he').2 (hout e')
  have h2 : φ e ≤ ∑ e ∈ Finset.univ.filter (fun e => head e = o), φ e :=
    Finset.single_le_sum (fun e' _ => hφ e') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
  linarith

/-! ### Balances and decompositions in the two-layer network -/

-- The balance of a two-layer load, split over low copies, high copies and the bypass.
private theorem lBal (tail head : E → V) (lam : E → Bool) (s : V) (a b : E → ℝ) (β : ℝ)
    (u : V × Bool) :
    (incidenceMatrix (lTail tail s) (lHead head lam s)).mulVec (lFlow a b β) u =
      (∑ e, ((if (head e, lam e) = u then (1 : ℝ) else 0) -
          (if (tail e, false) = u then 1 else 0)) * a e) +
        ((∑ e, ((if (head e, true) = u then (1 : ℝ) else 0) -
          (if (tail e, true) = u then 1 else 0)) * b e) +
        ((if (s, true) = u then (1 : ℝ) else 0) - (if (s, false) = u then 1 else 0)) * β) := by
  rw [bal_eq, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  rfl

-- The balance at a low copy of a vertex.
private theorem lBal_low (tail head : E → V) (lam : E → Bool) (s : V) (a b : E → ℝ) (β : ℝ)
    (v : V) :
    (incidenceMatrix (lTail tail s) (lHead head lam s)).mulVec (lFlow a b β) (v, false) =
      (∑ e, ((if head e = v ∧ lam e = false then (1 : ℝ) else 0) -
          (if tail e = v then 1 else 0)) * a e) - (if s = v then β else 0) := by
  rw [lBal]
  simp only [Prod.mk.injEq, and_true, and_false, Bool.true_eq_false, ite_false, sub_self,
    zero_mul, Finset.sum_const_zero, zero_add, zero_sub]
  split_ifs <;> ring

-- The balance at a high copy of a vertex.
private theorem lBal_high (tail head : E → V) (lam : E → Bool) (s : V) (a b : E → ℝ) (β : ℝ)
    (v : V) :
    (incidenceMatrix (lTail tail s) (lHead head lam s)).mulVec (lFlow a b β) (v, true) =
      (∑ e, (if head e = v ∧ lam e = true then (1 : ℝ) else 0) * a e) +
        (incidenceMatrix tail head).mulVec b v + (if s = v then β else 0) := by
  rw [lBal, bal_eq tail head b v]
  simp only [Prod.mk.injEq, and_true, and_false, Bool.false_eq_true, ite_false, sub_zero]
  split_ifs <;> ring

-- Forgetting the layers counts each arc once for its low and once for its high copy.
omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem count_filterMap_lArc [BEq E] [LawfulBEq E] [BEq (E ⊕ E ⊕ Unit)]
    [LawfulBEq (E ⊕ E ⊕ Unit)] (W : List (E ⊕ E ⊕ Unit)) (e : E) :
    (W.filterMap lArc).count e = W.count (.inl e) + W.count (.inr (.inl e)) := by
  induction W with
  | nil => simp
  | cons a W ih =>
    rcases a with e' | e' | u
    · rw [List.filterMap_cons_some (show lArc (Sum.inl e') = some e' from rfl), List.count_cons,
        List.count_cons, List.count_cons, ih]
      by_cases h : e' = e
      · subst h
        simp
        omega
      · have h2 : (Sum.inl e' : E ⊕ E ⊕ Unit) ≠ Sum.inl e := fun h' => h (Sum.inl_injective h')
        simp [h, h2]
    · rw [List.filterMap_cons_some
        (show lArc (Sum.inr (Sum.inl e') : E ⊕ E ⊕ Unit) = some e' from rfl), List.count_cons,
        List.count_cons, List.count_cons, ih]
      by_cases h : e' = e
      · subst h
        simp
        omega
      · have h2 : (Sum.inr (Sum.inl e') : E ⊕ E ⊕ Unit) ≠ Sum.inr (Sum.inl e) :=
          fun h' => h (Sum.inl_injective (Sum.inr_injective h'))
        simp [h, h2]
    · rw [List.filterMap_cons_none
        (show lArc (Sum.inr (Sum.inr u) : E ⊕ E ⊕ Unit) = none from rfl), List.count_cons,
        List.count_cons, ih]
      simp

-- The same for the volumes of a family of walks.
omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem edgeVolume_lArc {P : Type*} [Fintype P] (W : P → List (E ⊕ E ⊕ Unit))
    (d : P → ℝ) (e : E) :
    edgeVolume (fun j => (W j).filterMap lArc) d e =
      edgeVolume W d (.inl e) + edgeVolume W d (.inr (.inl e)) := by
  unfold edgeVolume
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- `edgeVolume` counts with the equality-derived `BEq`; `Sum` also has a derived one.
  rw [← mul_add, @count_filterMap_lArc E instBEqOfDecidableEq _ instBEqOfDecidableEq _ (W j) e,
    Nat.cast_add]

-- A nonnegative load on the two-layer network, conserved away from the source `(s, false)`
-- and the two copies of the sink, is carried by positively weighted walks from `(s, false)`
-- to a copy of `t`.
private theorem lDecomp {tail head : E → V} {s t : V} (lam : E → Bool) (rank : V → ℕ)
    (hr : ∀ e, rank (tail e) < rank (head e)) (hs : ∀ e, head e ≠ s) (ht : ∀ e, tail e ≠ t)
    (hst : s ≠ t) {a b : E → ℝ} {β : ℝ} (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e) (hβ : 0 ≤ β)
    (hcons : ∀ u : V × Bool, u ≠ (s, false) → u ≠ (t, false) → u ≠ (t, true) →
      (incidenceMatrix (lTail tail s) (lHead head lam s)).mulVec (lFlow a b β) u = 0) :
    ∃ (k : ℕ) (W : Fin k → List (E ⊕ E ⊕ Unit)) (d : Fin k → ℝ) (c : Fin k → Bool),
      (∀ j, 0 < d j) ∧
        (∀ j, IsArcWalk (lTail tail s) (lHead head lam s) (s, false) (t, c j) (W j)) ∧
          edgeVolume W d = lFlow a b β := by
  have hφ : ∀ a', 0 ≤ lFlow a b β a' := by
    rintro (e | e | u)
    · exact ha e
    · exact hb e
    · exact hβ
  have hT : IsTerminalFlow (lTail tail s) (lHead head lam s) (lFlow a b β) := by
    refine ⟨hφ, fun u ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ => hcons u ?_ ?_ ?_⟩
    · rintro rfl
      exact lHead_ne_source hs lam a₁ ha₁
    · rintro rfl
      exact lTail_ne_sink ht hst false a₂ ha₂
    · rintro rfl
      exact lTail_ne_sink ht hst true a₂ ha₂
  obtain ⟨k, p, w, -, hpos, hvol⟩ :=
    exists_terminalPath_decomposition (lRank rank) (lRank_lt rank hr lam s) hT
  have hload : ∀ j, ∀ a' ∈ (p j).edges, 0 < lFlow a b β a' := by
    intro j a' ha'
    rw [← hvol]
    exact lt_of_lt_of_le (hpos j).1 (le_edgeVolume_of_mem _ (fun i => (hpos i).1.le) ha')
  have horig : ∀ j, (p j).origin = (s, false) := by
    intro j
    obtain ⟨a₁, rest, hc⟩ := List.exists_cons_of_ne_nil (hpos j).2
    have hwalk := (p j).walk
    rw [hc] at hwalk
    have htail : lTail tail s a₁ = (p j).origin := arcWalk_tail_head hwalk
    have hmem : a₁ ∈ (p j).edges := by
      rw [hc]
      exact List.mem_cons_self
    by_contra hne
    have hneg := bal_neg_of_no_in hφ (p j).source htail (hload j a₁ hmem)
    rw [hcons _ hne (fun h => lTail_ne_sink ht hst false a₁ (htail.trans h))
      (fun h => lTail_ne_sink ht hst true a₁ (htail.trans h))] at hneg
    exact lt_irrefl 0 hneg
  have hdest : ∀ j, (p j).dest = (t, (p j).dest.2) := by
    intro j
    have hne := (hpos j).2
    have hhead : lHead head lam s ((p j).edges.getLast hne) = (p j).dest :=
      (p j).walk.2.2.2 _ (Option.mem_def.mpr (List.getLast?_eq_some_getLast hne))
    have hmem : (p j).edges.getLast hne ∈ (p j).edges := List.getLast_mem hne
    have hpos' := bal_pos_of_no_out hφ (p j).sink hhead (hload j _ hmem)
    by_contra hd
    have h1 : (p j).dest.1 ≠ t := fun h => hd (Prod.ext h rfl)
    rw [hcons _ (fun h => lHead_ne_source hs lam _ (hhead.trans h))
      (fun h => h1 (congrArg Prod.fst h)) (fun h => h1 (congrArg Prod.fst h))] at hpos'
    exact lt_irrefl 0 hpos'
  refine ⟨k, fun j => (p j).edges, w, fun j => (p j).dest.2, fun j => (hpos j).1,
    fun j => ?_, hvol⟩
  have hw := (p j).walk
  rw [horig j, hdest j] at hw
  exact hw

-- If every path avoiding the arc `a` has indicator `1`, the indicator-weighted total is at
-- least the total weight minus the volume on `a`.
private theorem sum_sub_edgeVolume_le {A P : Type*} [Fintype P] [DecidableEq A]
    (edges : P → List A) {w : P → ℝ} (hw : ∀ i, 0 ≤ w i) (a : A) {ind : P → ℝ}
    (hind : ∀ j, 0 ≤ ind j) (h1 : ∀ j, a ∉ edges j → ind j = 1) :
    ∑ j, w j - edgeVolume edges w a ≤ ∑ j, w j * ind j := by
  unfold edgeVolume
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases ha : a ∈ edges j
  · have hc : (1 : ℝ) ≤ ((edges j).count a : ℝ) := by
      exact_mod_cast List.count_pos_iff.mpr ha
    nlinarith [hw j, hind j]
  · rw [h1 j ha, List.count_eq_zero_of_not_mem ha]
    simp

/-! ### Upper bound: truncation at the first marked arc -/

-- Truncate an arc list just after its first marked arc.
private def firstHitPrefix (M : Finset E) : List E → List E
  | [] => []
  | e :: l => if e ∈ M then [e] else e :: firstHitPrefix M l

-- The truncation is a sublist.
omit [Fintype E] in
private theorem firstHitPrefix_sublist (M : Finset E) :
    ∀ l : List E, (firstHitPrefix M l).Sublist l
  | [] => List.Sublist.slnil
  | e :: l => by
    unfold firstHitPrefix
    split_ifs
    · exact (List.nil_sublist l).cons_cons e
    · exact (firstHitPrefix_sublist M l).cons_cons e

-- Truncating a walk that meets a marked arc gives a walk into the fresh sink of the
-- redirected network.
omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem firstHitPrefix_walk {tail head : E → V} (M : Finset E) :
    ∀ (l : List E) (o d : V), IsArcWalk tail head o d l →
      l.any (fun e => decide (e ∈ M)) = true →
      IsArcWalk (fun e => some (tail e)) (redirectedHead M head) (some o) none
        (firstHitPrefix M l)
  | [], o, d, _, hany => by simp at hany
  | e :: l, o, d, hw, hany => by
    obtain ⟨hte, hrest⟩ := walk_cons_pair hw
    unfold firstHitPrefix
    split_ifs with he
    · exact walk_singleton (by simp [hte]) (by simp [redirectedHead, he])
    · have hany' : l.any (fun e => decide (e ∈ M)) = true := by
        simpa [he] using hany
      have hred : redirectedHead M head e = some (head e) := by simp [redirectedHead, he]
      refine walk_cons_mk (tail := fun e => some (tail e)) (head := redirectedHead M head)
        (by simp [hte]) ?_
      rw [hred]
      exact firstHitPrefix_walk M l (head e) d hrest hany'

-- Every attainable marked weight is at most the maximum first-hit flow.
private theorem le_maximumFirstHitFlow {tail head : E → V} {s t : V} {x : E → ℝ}
    (hx : ∀ e, 0 ≤ x e) {M : Finset E} {z : ℝ}
    (hz : z ∈ attainableMarkedWeights tail head s t x M) :
    z ≤ maximumFirstHitFlow tail head x s M := by
  obtain ⟨I, inst, p, w, hp, hw, hvol, rfl⟩ := hz
  let _ : Fintype I := inst
  let q : I → List E := fun i =>
    if (p i).any (fun e => decide (e ∈ M)) then firstHitPrefix M (p i) else []
  let dest : I → Option V := fun i =>
    if (p i).any (fun e => decide (e ∈ M)) then none else some s
  have hq : ∀ i, IsArcWalk (fun e => some (tail e)) (redirectedHead M head) (some s) (dest i)
      (q i) := by
    intro i
    by_cases hg : (p i).any (fun e => decide (e ∈ M)) = true
    · simp only [q, dest, hg, ite_true]
      exact firstHitPrefix_walk M (p i) s t (hp i) hg
    · simp only [q, dest, hg]
      exact walk_nil
  have hfeas : IsArcFeasible (fun e => some (tail e)) (redirectedHead M head) x (some s) none
      (edgeVolume q w) := by
    refine ⟨edgeVolume_nonneg q hw, fun e => ?_, fun u hus hun => ?_⟩
    · rw [← hvol]
      unfold edgeVolume
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
      have hc : (q i).count e ≤ (p i).count e := by
        simp only [q]
        split_ifs
        · exact (firstHitPrefix_sublist M (p i)).count_le e
        · simp
      exact_mod_cast hc
    · rw [incidenceMatrix_mulVec_edgeVolume hq]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h1 : (if dest i = u then (1 : ℝ) else 0) = 0 := by
        simp only [dest]
        split_ifs with h2 h3 h3 <;> simp_all
      rw [h1, ite_eq_right (Ne.symm hus)]
      ring
  have hval : -((incidenceMatrix (fun e => some (tail e)) (redirectedHead M head)).mulVec
      (edgeVolume q w) (some s)) = markedPathWeight M p w := by
    rw [incidenceMatrix_mulVec_edgeVolume hq]
    unfold markedPathWeight
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hg : (p i).any (fun e => decide (e ∈ M)) = true
    · have hd : dest i = none := ite_eq_left hg
      rw [hd, ite_eq_left hg]
      simp
    · have hd : dest i = some s := ite_eq_right hg
      rw [hd, ite_eq_right hg]
      simp
  rw [← hval]
  exact value_le_maximumArcFlowValue hx (by simp) hfeas

/-! ### Lower bound: the paths avoiding the marked arcs -/

-- Every attainable marked weight is at least the source outflow minus the maximum
-- avoiding flow.
private theorem sub_maximumAvoidingFlow_le {tail head : E → V} {s t : V} (hst : s ≠ t)
    {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) {M : Finset E} {z : ℝ}
    (hz : z ∈ attainableMarkedWeights tail head s t x M) :
    -((incidenceMatrix tail head).mulVec x s) - maximumAvoidingFlow tail head x s t M ≤ z := by
  obtain ⟨I, inst, p, w, hp, hw, hvol, rfl⟩ := hz
  let _ : Fintype I := inst
  let wb : I → ℝ := fun i => if (p i).any (fun e => decide (e ∈ M)) then 0 else w i
  have hwb : ∀ i, 0 ≤ wb i := by
    intro i
    simp only [wb]
    split_ifs
    · exact le_rfl
    · exact hw i
  have hbM : ∀ e, ¬ e ∉ M → edgeVolume p wb e = 0 := by
    intro e he
    rw [not_not] at he
    unfold edgeVolume
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [wb]
    split_ifs with hg
    · simp
    · have hne : e ∉ p i := fun hm => hg (List.any_eq_true.mpr ⟨e, hm, by simp [he]⟩)
      simp [List.count_eq_zero_of_not_mem hne]
  have hbal : ∀ v, (incidenceMatrix (fun e : {e : E // e ∉ M} => tail e.1)
      (fun e => head e.1)).mulVec (fun e => edgeVolume p wb e.1) v =
        ∑ i, wb i * ((if t = v then 1 else 0) - (if s = v then 1 else 0)) := by
    intro v
    rw [bal_subtype (fun e => e ∉ M) (edgeVolume p wb) hbM v,
      incidenceMatrix_mulVec_edgeVolume hp]
  have hfeas : IsArcFeasible (fun e : {e : E // e ∉ M} => tail e.1) (fun e => head e.1)
      (fun e => x e.1) s t (fun e => edgeVolume p wb e.1) := by
    refine ⟨fun e : {e : E // e ∉ M} => edgeVolume_nonneg p hwb e.1, fun e => ?_,
      fun v hvs hvt => ?_⟩
    · change edgeVolume p wb e.1 ≤ x e.1
      rw [← hvol]
      unfold edgeVolume
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      simp only [wb]
      split_ifs
      · exact hw i
      · exact le_rfl
    · rw [hbal]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right (Ne.symm hvt), ite_eq_right (Ne.symm hvs)]
      ring
  have hA := value_le_maximumArcFlowValue (fun e : {e : E // e ∉ M} => hx e.1) hst hfeas
  rw [hbal] at hA
  have htot := incidenceMatrix_mulVec_edgeVolume hp w s
  rw [hvol] at htot
  have hz : markedPathWeight M p w = ∑ i, w i - ∑ i, wb i := by
    unfold markedPathWeight
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [wb]
    split_ifs <;> ring
  simp only [ite_eq_right (Ne.symm hst), ite_true, zero_sub, mul_neg, mul_one,
    Finset.sum_neg_distrib, neg_neg] at hA htot
  unfold maximumAvoidingFlow
  rw [hz, htot]
  linarith

/-! ### Attainment of both endpoints -/

-- The total weight of a decomposition into walks from `s` to `t ≠ s` is the source outflow.
private theorem sum_weight_eq {tail head : E → V} {s t : V} (hst : s ≠ t) {k : ℕ}
    {P : Fin k → List E} (hP : ∀ j, IsArcWalk tail head s t (P j)) (d : Fin k → ℝ) :
    ∑ j, d j = -((incidenceMatrix tail head).mulVec (edgeVolume P d) s) := by
  rw [incidenceMatrix_mulVec_edgeVolume hP d s]
  simp only [ite_eq_right (Ne.symm hst), ite_true, zero_sub, mul_neg, mul_one,
    Finset.sum_neg_distrib, neg_neg]

-- The maximum first-hit flow is attained.
private theorem maximumFirstHitFlow_mem {tail head : E → V} {s t : V} (hst : s ≠ t)
    (hs : ∀ e, head e ≠ s) (ht : ∀ e, tail e ≠ t) (rank : V → ℕ)
    (hr : ∀ e, rank (tail e) < rank (head e)) {x : E → ℝ} (hx : ∀ e, 0 ≤ x e)
    (hbal : ∀ v, v ≠ s → v ≠ t → (incidenceMatrix tail head).mulVec x v = 0) (M : Finset E) :
    maximumFirstHitFlow tail head x s M ∈ attainableMarkedWeights tail head s t x M := by
  obtain ⟨h, ⟨hh0, hhx, hhc⟩, hY⟩ := exists_maximum_flow (tail := fun e => some (tail e))
    (head := redirectedHead M head) hx (s := some s) (t := none) (by simp)
  change _ = maximumFirstHitFlow tail head x s M at hY
  set Y := maximumFirstHitFlow tail head x s M
  set U := -((incidenceMatrix tail head).mulVec x s) with hU
  have hs' : ∀ e, redirectedHead M head e ≠ some s := by
    intro e
    unfold redirectedHead
    split_ifs
    · simp
    · simpa using hs e
  have hYU : Y ≤ U := by
    rw [← hY, hU, neg_bal_of_no_in hs', neg_bal_of_no_in hs]
    refine Finset.sum_le_sum fun e _ => ?_
    simp only [Option.some.injEq]
    split_ifs
    · exact hhx e
    · exact le_rfl
  have hkey0 : ∀ v, ∑ e, ((if head e = v ∧ decide (e ∈ M) = false then (1 : ℝ) else 0) -
      (if tail e = v then 1 else 0)) * h e =
        (incidenceMatrix (fun e => some (tail e)) (redirectedHead M head)).mulVec h (some v) := by
    intro v
    rw [bal_eq]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : e ∈ M <;> simp [redirectedHead, he]
  have hkey1 : ∀ v, ∑ e, (if head e = v ∧ decide (e ∈ M) = true then (1 : ℝ) else 0) * h e -
      (incidenceMatrix tail head).mulVec h v =
        -(incidenceMatrix (fun e => some (tail e)) (redirectedHead M head)).mulVec h (some v) := by
    intro v
    rw [bal_eq, bal_eq, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : e ∈ M <;> by_cases hv : head e = v <;> by_cases ht' : tail e = v <;>
      simp [redirectedHead, he, hv, ht']
  obtain ⟨k, W, d, c, hd, hW, hvol⟩ := lDecomp (fun e => decide (e ∈ M)) rank hr hs ht hst
    (a := h) (b := x - h) (β := U - Y) hh0 (fun e => sub_nonneg.mpr (hhx e))
    (sub_nonneg.mpr hYU) (by
      rintro ⟨v, _ | _⟩ h1 h2 h3
      · have hvs : v ≠ s := fun h' => h1 (by rw [h'])
        rw [lBal_low, ite_eq_right (Ne.symm hvs), sub_zero, hkey0]
        exact hhc (some v) (by simpa using hvs) (by simp)
      · have hvt : v ≠ t := fun h' => h3 (by rw [h'])
        rw [lBal_high, Matrix.mulVec_sub, Pi.sub_apply]
        have hk := hkey1 v
        by_cases hvs : v = s
        · rw [ite_eq_left hvs.symm]
          rw [hvs] at hk ⊢
          linarith
        · rw [ite_eq_right (Ne.symm hvs), hbal v hvs hvt]
          have h0 := hhc (some v) (by simpa using hvs) (by simp)
          linarith)
  have hsf : ((s, false) : V × Bool) ≠ (t, false) := fun h' => hst (congrArg Prod.fst h')
  have hc : ∀ j, c j = true := by
    have hbt := incidenceMatrix_mulVec_edgeVolume hW d (t, false)
    rw [hvol, lBal_low, hkey0, hhc (some t) (by simpa using Ne.symm hst) (by simp),
      ite_eq_right hst, sub_zero] at hbt
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
      rw [ite_eq_right hsf, sub_zero]
      exact mul_nonneg (hd j).le (by split_ifs <;> norm_num))).mp hbt.symm
    intro j
    have hj := hzero j (Finset.mem_univ j)
    rw [ite_eq_right hsf, sub_zero] at hj
    by_contra hcj
    have hcj' : c j = false := by simpa using hcj
    rw [hcj', ite_eq_left rfl, mul_one] at hj
    exact (hd j).ne' hj
  let P : Fin k → List E := fun j => (W j).filterMap lArc
  have hP : ∀ j, IsArcWalk tail head s t (P j) := fun j => lWalk_proj (W j) _ _ (hW j)
  have hPvol : edgeVolume P d = x := by
    funext e
    rw [edgeVolume_lArc, hvol]
    simp [lFlow]
  have hz : markedPathWeight M P d ∈ attainableMarkedWeights tail head s t x M :=
    ⟨Fin k, inferInstance, P, d, hP, fun j => (hd j).le, hPvol, rfl⟩
  have hsum : ∑ j, d j = U := by rw [sum_weight_eq hst hP d, hPvol]
  have hbyp : edgeVolume W d (.inr (.inr ())) = U - Y := by rw [hvol]; rfl
  have hge : Y ≤ markedPathWeight M P d := by
    have h1 := sum_sub_edgeVolume_le W (fun j => (hd j).le) (.inr (.inr ()))
      (ind := fun j => if (P j).any (fun e => decide (e ∈ M)) then 1 else 0)
      (fun j => by split_ifs <;> norm_num) (fun j hb => by
        have hWj := hW j
        rw [hc j] at hWj
        obtain ⟨e, he, hm⟩ := lWalk_cross (W j) s t hWj hb
        have hany : (P j).any (fun e => decide (e ∈ M)) = true :=
          List.any_eq_true.mpr ⟨e, List.mem_filterMap.mpr ⟨.inl e, hm, rfl⟩, he⟩
        simp [hany])
    rw [hsum, hbyp] at h1
    unfold markedPathWeight
    linarith
  have heq : markedPathWeight M P d = Y := le_antisymm (le_maximumFirstHitFlow hx hz) hge
  rw [← heq]
  exact hz

-- The source outflow minus the maximum avoiding flow is attained.
private theorem sub_maximumAvoidingFlow_mem {tail head : E → V} {s t : V} (hst : s ≠ t)
    (hs : ∀ e, head e ≠ s) (ht : ∀ e, tail e ≠ t) (rank : V → ℕ)
    (hr : ∀ e, rank (tail e) < rank (head e)) {x : E → ℝ} (hx : ∀ e, 0 ≤ x e)
    (hbal : ∀ v, v ≠ s → v ≠ t → (incidenceMatrix tail head).mulVec x v = 0) (M : Finset E) :
    -((incidenceMatrix tail head).mulVec x s) - maximumAvoidingFlow tail head x s t M ∈
      attainableMarkedWeights tail head s t x M := by
  obtain ⟨g', ⟨hg0, hgx, hgc⟩, hA⟩ := exists_maximum_flow
    (tail := fun e : {e : E // e ∉ M} => tail e.1) (head := fun e => head e.1)
    (cap := fun e => x e.1) (fun e => hx e.1) hst
  change _ = maximumAvoidingFlow tail head x s t M at hA
  set A := maximumAvoidingFlow tail head x s t M
  set U := -((incidenceMatrix tail head).mulVec x s) with hU
  let g : E → ℝ := fun e => if he : e ∈ M then 0 else g' ⟨e, he⟩
  have hgM : ∀ e, ¬ e ∉ M → g e = 0 := fun e he => dite_eq_left (not_not.mp he)
  have hg'g : (fun e : {e : E // e ∉ M} => g e.1) = g' := funext fun e => dite_eq_right e.2
  have hgbal : ∀ v, (incidenceMatrix tail head).mulVec g v =
      (incidenceMatrix (fun e : {e : E // e ∉ M} => tail e.1) (fun e => head e.1)).mulVec
        g' v := by
    intro v
    rw [← hg'g, bal_subtype (fun e => e ∉ M) g hgM v]
  have hgnn : ∀ e, 0 ≤ g e := by
    intro e
    by_cases he : e ∈ M
    · simp [g, he]
    · simp only [g, he, dite_false]
      exact hg0 _
  have hgle : ∀ e, g e ≤ x e := by
    intro e
    by_cases he : e ∈ M
    · simp only [g, he, dite_true]
      exact hx e
    · simp only [g, he, dite_false]
      exact hgx ⟨e, he⟩
  have hgc' : ∀ v, v ≠ s → v ≠ t → (incidenceMatrix tail head).mulVec g v = 0 :=
    fun v hvs hvt => by rw [hgbal]; exact hgc v hvs hvt
  have hAs : -((incidenceMatrix tail head).mulVec g s) = A := by rw [hgbal]; exact hA
  have hAt : (incidenceMatrix tail head).mulVec g t = A := by
    have hsum := sum_incidenceMatrix_mulVec_eq_zero tail head g
    rw [Fintype.sum_eq_add s t hst (fun v hv => hgc' v hv.1 hv.2)] at hsum
    linarith
  have hAU : A ≤ U := by
    rw [← hAs, hU, neg_bal_of_no_in hs, neg_bal_of_no_in hs]
    refine Finset.sum_le_sum fun e _ => ?_
    split_ifs
    · exact hgle e
    · exact le_rfl
  obtain ⟨k, W, d, c, hd, hW, hvol⟩ := lDecomp (fun _ => false) rank hr hs ht hst
    (a := g) (b := x - g) (β := U - A) hgnn (fun e => sub_nonneg.mpr (hgle e))
    (sub_nonneg.mpr hAU) (by
      rintro ⟨v, _ | _⟩ h1 h2 h3
      · have hvs : v ≠ s := fun h' => h1 (by rw [h'])
        have hvt : v ≠ t := fun h' => h2 (by rw [h'])
        rw [lBal_low, ite_eq_right (Ne.symm hvs), sub_zero]
        simp only [and_true]
        rw [← bal_eq]
        exact hgc' v hvs hvt
      · have hvt : v ≠ t := fun h' => h3 (by rw [h'])
        rw [lBal_high]
        simp only [Bool.false_eq_true, and_false, ite_false, zero_mul, Finset.sum_const_zero,
          zero_add]
        rw [Matrix.mulVec_sub, Pi.sub_apply]
        by_cases hvs : v = s
        · rw [ite_eq_left hvs.symm, hvs]
          linarith
        · rw [ite_eq_right (Ne.symm hvs), hbal v hvs hvt, hgc' v hvs hvt]
          ring)
  let P : Fin k → List E := fun j => (W j).filterMap lArc
  have hP : ∀ j, IsArcWalk tail head s t (P j) := fun j => lWalk_proj (W j) _ _ (hW j)
  have hPvol : edgeVolume P d = x := by
    funext e
    rw [edgeVolume_lArc, hvol]
    simp [lFlow]
  have hz : markedPathWeight M P d ∈ attainableMarkedWeights tail head s t x M :=
    ⟨Fin k, inferInstance, P, d, hP, fun j => (hd j).le, hPvol, rfl⟩
  have hsum : ∑ j, d j = U := by rw [sum_weight_eq hst hP d, hPvol]
  have hlowbad : ∀ j, c j = false → (P j).any (fun e => decide (e ∈ M)) = false := by
    intro j hcj
    have hWj := hW j
    rw [hcj] at hWj
    have hall := lWalk_low (W j) _ t hWj
    rw [Bool.eq_false_iff]
    intro hany
    obtain ⟨e, hmem, he⟩ := List.any_eq_true.mp hany
    obtain ⟨a', ha', hae⟩ := List.mem_filterMap.mp hmem
    obtain ⟨e', rfl⟩ := hall a' ha'
    simp only [lArc, Option.some.injEq] at hae
    subst hae
    have hpos : 0 < g e' := by
      have hle := le_edgeVolume_of_mem W (fun i => (hd i).le) ha'
      rw [hvol] at hle
      exact lt_of_lt_of_le (hd j) hle
    exact hpos.ne' (hgM e' (by simpa using he))
  have hsf : ((s, false) : V × Bool) ≠ (t, false) := fun h' => hst (congrArg Prod.fst h')
  have hlow : ∑ j, d j * (if c j = false then 1 else 0) = A := by
    have hbt := incidenceMatrix_mulVec_edgeVolume hW d (t, false)
    rw [hvol, lBal_low] at hbt
    simp only [and_true] at hbt
    rw [← bal_eq, hAt, ite_eq_right hst, sub_zero] at hbt
    rw [hbt]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_eq_right hsf, sub_zero]
    rcases Bool.eq_false_or_eq_true (c j) with hcj | hcj <;> simp [hcj]
  have hle : markedPathWeight M P d ≤ U - A := by
    rw [← hsum, ← hlow, ← Finset.sum_sub_distrib]
    unfold markedPathWeight
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hcj : c j = false
    · rw [hlowbad j hcj]
      simp [hcj]
    · have hct : c j = true := by simpa using hcj
      simp only [hct, Bool.true_eq_false, ite_false, mul_zero, sub_zero]
      split_ifs
      · simp
      · simpa using (hd j).le
  have heq : markedPathWeight M P d = U - A :=
    le_antisymm hle (sub_maximumAvoidingFlow_le hst hx hz)
  rw [← heq]
  exact hz

end

/-- **Range of marked path weight.** In a finite directed acyclic network let `s` have no
incoming arc and `t` no outgoing arc, with `s ≠ t`. Fix nonnegative real loads conserved
at every other vertex. Over all path decompositions of these loads the attainable weight
of paths meeting a given set of arc labels is a nonempty closed interval. Its lower endpoint
is the source outflow minus the maximum flow with the marked arcs deleted. Its upper endpoint
is the maximum flow after redirecting their heads to a fresh sink. Both networks use the
original capacities on their surviving labels, including parallel labels.

Source: H. Zheng, C. Ma and C. Kingsford (2022), §2.4.1, Theorem 1,
<https://doi.org/10.1089/cmb.2021.0444>. -/
theorem attainableMarkedWeights_bounds
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (tail head : E → V) (s t : V) (hst : s ≠ t)
    (hs : ∀ e, head e ≠ s) (ht : ∀ e, tail e ≠ t)
    (rank : V → ℕ) (hr : ∀ e, rank (tail e) < rank (head e))
    (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hbal : ∀ v, v ≠ s → v ≠ t → (incidenceMatrix tail head).mulVec x v = 0) (M : Finset E) :
    let lo := -((incidenceMatrix tail head).mulVec x s) - maximumAvoidingFlow tail head x s t M
    let hi := maximumFirstHitFlow tail head x s M
    lo ≤ hi ∧ attainableMarkedWeights tail head s t x M = Set.Icc lo hi := by
  intro lo hi
  have hlo : lo ∈ attainableMarkedWeights tail head s t x M :=
    sub_maximumAvoidingFlow_mem hst hs ht rank hr hx hbal M
  have hhi : hi ∈ attainableMarkedWeights tail head s t x M :=
    maximumFirstHitFlow_mem hst hs ht rank hr hx hbal M
  refine ⟨le_maximumFirstHitFlow hx hlo, Set.Subset.antisymm
    (fun z hz => ⟨sub_maximumAvoidingFlow_le hst hx hz, le_maximumFirstHitFlow hx hz⟩) ?_⟩
  exact Icc_subset_segment.trans
    ((convex_attainableMarkedWeights tail head s t x M).segment_subset hlo hhi)

end MathlibExt.Combinatorics.Graph.ArcNetwork
