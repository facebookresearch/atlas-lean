/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BackwardInduction
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic

/-!
# Rectangles of behavioral subgame-perfect payoffs

The trees have two players, no chance moves, and any positive finite number of actions at a
decision. Payoffs are general-sum. A rectangle can be a point or a segment.

Source: Yoav Shoham and Kevin Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html), Revision 1.1 (2010), §5.1, Theorem 5.1.6, pp. 128–129 (payoff-set representation). For the deterministic-child and tie merge and the leaf grid, see Littman, Ravi, Talwar and Zinkevich, [DIMACS TR 2006-14](https://archive.dimacs.rutgers.edu/archive/TechnicalReports/TechReports/2006/2006-14.pdf), July 2006, §2. No running-time bound is asserted here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.RectangularSubgamePayoffs

open Convexity Set Finset

/-- **A behavioral profile specifies a distribution at every decision.** It also includes a
continuation profile for each child, whether or not play visits it.

Source: Littman et al., [DIMACS TR 2006-14](https://archive.dimacs.rutgers.edu/archive/TechnicalReports/TechReports/2006/2006-14.pdf), July 2006, §1.2 (joint strategies). -/
def Behavior : PerfectInfoGame Bool → Type
  | .leaf _ => Unit
  | .node _ (n := n) c => StdSimplex ℝ (Fin (n + 1)) × ((k : Fin (n + 1)) → Behavior (c k))

/-- **The behavioral payoff averages continuation payoffs.** A terminal position pays its own
reward vector; a decision uses the action probabilities specified at that position.

Source: Littman et al., [DIMACS TR 2006-14](https://archive.dimacs.rutgers.edu/archive/TechnicalReports/TechReports/2006/2006-14.pdf), July 2006, §1.2, equation (1) (payoff). -/
noncomputable def gain : (g : PerfectInfoGame Bool) → Behavior g → Bool → ℝ
  | .leaf u, _, i => u i
  | .node _ c, s, i => ∑ k, s.1.weights k * gain (c k) (s.2 k) i

/-- **A unilateral deviation holds the other player's distributions fixed.** This agreement is
required recursively in every continuation, including ones assigned zero probability.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html), Revision 1.1 (2010), §5.1 (deviations); behavioral distributions are used here. -/
def Deviates (d : Bool) : (g : PerfectInfoGame Bool) → Behavior g → Behavior g → Prop
  | .leaf _, _, _ => True
  | .node i c, s, t => (d ≠ i → t.1 = s.1) ∧ ∀ k, Deviates d (c k) (s.2 k) (t.2 k)

/-- **Subgame perfection rules out profitable deviations in every subtree.** At a decision the
whole profile must resist each player's unilateral changes, and every continuation must itself
be subgame perfect. A terminal profile always qualifies.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html), Revision 1.1 (2010), §5.1, Theorem 5.1.6, pp. 128–129 (subgame-perfect payoffs). The recursive behavioral encoding is used here. -/
def IsSPE : (g : PerfectInfoGame Bool) → Behavior g → Prop
  | .leaf _, _ => True
  | .node i c, s => (∀ k, IsSPE (c k) (s.2 k)) ∧ ∀ d t,
      Deviates d (.node i c) s t → gain (.node i c) t d ≤ gain (.node i c) s d

/-- **The payoff set includes every behavioral SPE.** A vector belongs exactly when it is the
expected payoff of a profile satisfying subgame perfection.

Source: Littman et al., [DIMACS TR 2006-14](https://archive.dimacs.rutgers.edu/archive/TechnicalReports/TechReports/2006/2006-14.pdf), July 2006, §2 (utility profile set). -/
def payoffs (g : PerfectInfoGame Bool) : Set (Bool → ℝ) := {z | ∃ s, IsSPE g s ∧ gain g s = z}

private theorem dev_refl (d) (g) (s : Behavior g) : Deviates d g s s := by
  induction g with
  | leaf => trivial
  | node i c ih => exact ⟨fun _ => rfl, fun k => ih k _⟩

private theorem no_gain {g d} {s t : Behavior g} (hs : IsSPE g s) (h : Deviates d g s t) :
    gain g t d ≤ gain g s d := by cases g with
  | leaf => exact le_rfl
  | node => exact hs.2 d t h

private theorem avg_const {K : Type*} [Fintype K] (p : StdSimplex ℝ K) (a : ℝ) :
    ∑ k, p.weights k * a = a := by rw [← Finset.sum_mul, p.total_of_fintype, one_mul]

private theorem node_opt {n : ℕ} {i : Bool} {c : Fin (n + 1) → PerfectInfoGame Bool}
    (s : Behavior (.node i c)) : IsSPE (.node i c) s ↔
    (∀ k, IsSPE (c k) (s.2 k)) ∧ ∀ k, gain (c k) (s.2 k) i ≤ gain (.node i c) s i := by
  constructor
  · intro hs
    refine ⟨hs.1, fun k => ?_⟩
    let t : Behavior (.node i c) := (.single k, s.2)
    have h := hs.2 i t ⟨fun h => (h rfl).elim, fun j => dev_refl _ _ _⟩
    simpa [gain, t, StdSimplex.weights_single, Finsupp.single_apply] using h
  · rintro ⟨hs, hm⟩
    refine ⟨hs, fun d t hd => ?_⟩
    have h := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (no_gain (hs k) (hd.2 k)) (t.1.nonneg k)
    refine h.trans ?_
    by_cases e : d = i
    · subst d
      exact (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hm k) (t.1.nonneg k)).trans_eq
        (avg_const t.1 _)
    · rw [hd.1 e]; rfl

/-- **The mover maximizes, while the other coordinate can interpolate between tied maximizers.**
Given a vector $v_k$ for each continuation, none may exceed $z$ in the mover's coordinate.
Two (possibly identical) maximizing actions must bracket the other coordinate of $z$.

Source: Littman et al., [DIMACS TR 2006-14](https://archive.dimacs.rutgers.edu/archive/TechnicalReports/TechReports/2006/2006-14.pdf), July 2006, §2, equation (3) (two-child merge); the finite-action bracketing formulation is used here. -/
def Brackets {K : Type*} (i : Bool) (v : K → Bool → ℝ) (z : Bool → ℝ) : Prop :=
  (∀ k, v k i ≤ z i) ∧ (∃ a, v a i = z i ∧ v a (!i) ≤ z (!i)) ∧
    ∃ b, v b i = z i ∧ z (!i) ≤ v b (!i)

private theorem avg_mono {K : Type*} [Fintype K] (p : StdSimplex ℝ K) {f g : K → ℝ}
    (h : ∀ k ∈ p.weights.support, f k ≤ g k) : ∑ k, p.weights k * f k ≤ ∑ k, p.weights k * g k := by
  apply Finset.sum_le_sum; intro k _
  by_cases hk : p.weights k = 0
  · simp [hk]
  · exact mul_le_mul_of_nonneg_left (h _ (Finsupp.mem_support_iff.mpr hk)) (p.nonneg k)

private theorem avg_brackets {K : Type*} [Fintype K] (i : Bool) (p : StdSimplex ℝ K)
    (v : K → Bool → ℝ) (z : Bool → ℝ) (hz : ∀ d, ∑ k, p.weights k * v k d = z d)
    (h : ∀ k, v k i ≤ z i) : Brackets i v z := by
  have hzero : ∑ k, p.weights k * (z i - v k i) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, avg_const, hz, sub_self]
  have hbest (k) (hk : k ∈ p.weights.support) : v k i = z i := by
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (p.nonneg k) (sub_nonneg.mpr (h k)))).mp hzero k (mem_univ _)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (Finsupp.mem_support_iff.mp hk))).symm
  obtain ⟨a, ha, hlo⟩ := p.weights.support.exists_min_image (fun k => v k (!i))
    p.support_weights_nonempty
  obtain ⟨b, hb, hhi⟩ := p.weights.support.exists_max_image (fun k => v k (!i))
    p.support_weights_nonempty
  exact ⟨h, ⟨a, hbest a ha, (avg_const p _).symm.le.trans ((avg_mono p hlo).trans_eq (hz _))⟩,
    b, hbest b hb, (hz _).symm.le.trans ((avg_mono p hhi).trans_eq (avg_const p _))⟩

private theorem brackets_avg {K : Type*} [Fintype K] {i : Bool} {v : K → Bool → ℝ} {z : Bool → ℝ}
    (h : Brackets i v z) : ∃ p : StdSimplex ℝ K, ∀ d, ∑ k, p.weights k * v k d = z d := by
  classical
  obtain ⟨_, ⟨a, ha, hal⟩, b, hb, hbu⟩ := h
  have hm : z (!i) ∈ segment ℝ (v a (!i)) (v b (!i)) := segment_eq_Icc (hal.trans hbu) ▸ ⟨hal, hbu⟩
  obtain ⟨r, s, hr, hs, hrs, he⟩ := hm
  refine ⟨.duple a b hr hs hrs, fun d => ?_⟩
  have hsum : ∑ k, (StdSimplex.duple a b hr hs hrs).weights k * v k d = r * v a d + s * v b d := by
    simp [StdSimplex.weights_duple, Finsupp.single_apply, add_mul, Finset.sum_add_distrib,
      ite_mul]
  rw [hsum]
  by_cases hd : d = i
  · rw [hd, ha, hb, ← add_mul, hrs, one_mul]
  · exact Bool.eq_not_of_ne hd ▸ he

/-- **The node merge gives exactly the behavioral SPE payoff set.** Choose an equilibrium
payoff in every child, including unreached children. A parent vector is attainable precisely
when some such choice brackets it. For two actions this retains the better continuation or,
at equality for the mover, the segment between the two chosen vectors.

Source: Littman et al., [DIMACS TR 2006-14](https://archive.dimacs.rutgers.edu/archive/TechnicalReports/TechReports/2006/2006-14.pdf), July 2006, §§1.2, 2, equations (1)–(3) (binary behavioral merge). The arbitrary finite-branching equivalence using full unilateral deviations is proved here. -/
theorem mem_payoffs_node {n : ℕ} (i : Bool) (c : Fin (n + 1) → PerfectInfoGame Bool)
    (z : Bool → ℝ) :
    z ∈ payoffs (.node i c) ↔ ∃ v, (∀ k, v k ∈ payoffs (c k)) ∧ Brackets i v z := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hc, hm⟩ := (node_opt s).mp hs
    exact ⟨_, fun k => ⟨s.2 k, hc k, rfl⟩, avg_brackets i s.1 _ _ (fun _ => rfl) hm⟩
  · rintro ⟨v, hv, h⟩
    choose s hs he using hv
    obtain ⟨p, hp⟩ := brackets_avg h
    let t : Behavior (.node i c) := (p, s)
    have ht : gain (.node i c) t = z := by funext d; simpa [gain, t, he] using hp d
    exact ⟨t, (node_opt t).mpr ⟨hs, fun k => by rw [ht, he]; exact h.1 k⟩, ht⟩

private theorem eq_coords (i : Bool) (x y : Bool → ℝ) :
    x = y ↔ x i = y i ∧ x (!i) = y (!i) := by
  refine ⟨fun e => ⟨congrFun e _, congrFun e _⟩, fun h => funext fun d => ?_⟩
  by_cases e : d = i
  · exact e ▸ h.1
  · exact Bool.eq_not_of_ne e ▸ h.2

/-- **A binary merge retains deterministic choices and fills the segment at a tie.** The two
continuation vectors must each be equilibrium payoffs in their own subtree. The parent may
select either vector when it is weakly better for the mover. It may interpolate in the other
coordinate precisely when the mover is indifferent between those two vectors.

Source: Littman et al., [DIMACS TR 2006-14](https://archive.dimacs.rutgers.edu/archive/TechnicalReports/TechReports/2006/2006-14.pdf), July 2006, §2, equation (3) (merge); Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html), Revision 1.1 (2010), §5.1, Theorem 5.1.6, pp. 128–129 (equilibrium payoffs). -/
theorem binary_merge (i : Bool) (L R : PerfectInfoGame Bool) (z : Bool → ℝ) :
    z ∈ payoffs (.node i ![L, R]) ↔ ∃ x ∈ payoffs L, ∃ y ∈ payoffs R,
      (z = x ∧ y i ≤ x i) ∨ (z = y ∧ x i ≤ y i) ∨
      (x i = y i ∧ z i = x i ∧ z (!i) ∈ Set.uIcc (x (!i)) (y (!i))) := by
  have pair (v : Fin 2 → Bool → ℝ) : Brackets i v z ↔
      (z = v 0 ∧ v 1 i ≤ v 0 i) ∨ (z = v 1 ∧ v 0 i ≤ v 1 i) ∨
      (v 0 i = v 1 i ∧ z i = v 0 i ∧ z (!i) ∈ Set.uIcc (v 0 (!i)) (v 1 (!i))) := by
    simp only [Brackets, Fin.forall_fin_two, Fin.exists_fin_two, eq_coords i z (v 0),
      eq_coords i z (v 1), Set.mem_uIcc]
    grind
  rw [mem_payoffs_node]
  constructor
  · rintro ⟨v, hv, h⟩
    exact ⟨v 0, hv 0, v 1, hv 1, (pair v).mp h⟩
  · rintro ⟨x, hx, y, hy, h⟩
    refine ⟨![x, y], ?_, (pair ![x, y]).mpr h⟩
    intro k
    fin_cases k <;> assumption

/-- **Merging rectangular continuation sets gives a union of rectangles.** For nonempty child
boxes $[l_k,h_k]$, the mover's payoff must exceed or equal all mover lower endpoints. For some
ordered pair $(a,b)$ it must not exceed either corresponding upper endpoint, while the other
payoff ranges from $l_a$ to $h_b$ in that coordinate. Each pair thus contributes one box,
possibly empty. Repeated indices encode deterministic play; distinct indices allow mixing.

Source: Littman et al., [DIMACS TR 2006-14](https://archive.dimacs.rutgers.edu/archive/TechnicalReports/TechReports/2006/2006-14.pdf), July 2006, §2, equation (3) (choice between two continuations and mixing at a tie). The endpoint formula for an arbitrary finite family is proved here. -/
theorem merge_boxes {K : Type*} (i : Bool) (l h : K → Bool → ℝ) (hne : ∀ k, l k ≤ h k)
    (z : Bool → ℝ) : (∃ v, (∀ k, v k ∈ Icc (l k) (h k)) ∧ Brackets i v z) ↔
      (∀ k, l k i ≤ z i) ∧ (∃ a, z i ≤ h a i ∧ l a (!i) ≤ z (!i)) ∧
      ∃ b, z i ≤ h b i ∧ z (!i) ≤ h b (!i) := by
  constructor
  · rintro ⟨v, hv, hall, ⟨a, ea, ha⟩, b, eb, hb⟩
    exact ⟨fun k => ((hv k).1 i).trans (hall k),
      ⟨a, ea ▸ (hv a).2 i, ((hv a).1 _).trans ha⟩, b, eb ▸ (hv b).2 i, hb.trans ((hv b).2 _)⟩
  · rintro ⟨hl, ⟨a, ea, ha⟩, b, eb, hb⟩
    let v k d := max (l k d) (min (z d) (h k d))
    have eq (k) (e : z i ≤ h k i) : v k i = z i := by simp [v, min_eq_left e, max_eq_right (hl k)]
    exact ⟨v, fun k => ⟨fun d => le_max_left .., fun d => max_le (hne k d) (min_le_right ..)⟩,
      fun k => max_le (hl k) (min_le_left ..), ⟨a, eq a ea, max_le ha (min_le_left ..)⟩,
      b, eq b eb, le_max_of_le_right (le_min le_rfl hb)⟩

/-- **Leaf count.** Each terminal occurrence counts once, even if its rewards occur elsewhere.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html), Revision 1.1 (2010), §5.1, Theorem 5.1.6, p. 128 (size parameter). -/
def leaves : PerfectInfoGame Bool → ℕ
  | .leaf _ => 1
  | .node _ c => ∑ k, leaves (c k)

/-- **Leaf coordinates** are the distinct terminal rewards for a given player.

Source: Littman et al., [DIMACS TR 2006-14](https://archive.dimacs.rutgers.edu/archive/TechnicalReports/TechReports/2006/2006-14.pdf), July 2006, §2, equations (4)–(8) (coordinate grid). -/
noncomputable def grid : PerfectInfoGame Bool → Bool → Finset ℝ
  | .leaf u, d => {u d}
  | .node _ c, d => univ.biUnion fun k => grid (c k) d

private theorem grid_card (g) (d) : (grid g d).card ≤ leaves g := by
  induction g with
  | leaf => simp [grid, leaves]
  | node i c ih => exact card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ih k)

private theorem leaf_mem (u z : Bool → ℝ) : z ∈ payoffs (.leaf u) ↔ z = u :=
  ⟨fun ⟨_, _, e⟩ => e.symm, fun e => ⟨(), trivial, e.symm⟩⟩

private theorem bounded (g) {z} (hz : z ∈ payoffs g) (d) :
    (∃ l ∈ grid g d, l ≤ z d) ∧ ∃ h ∈ grid g d, z d ≤ h := by
  induction g generalizing z with
  | leaf u => obtain rfl := (leaf_mem u z).mp hz; simp [grid]
  | node i c ih =>
    obtain ⟨v, hv, _, ⟨a, ea, ha⟩, b, eb, hb⟩ := (mem_payoffs_node i c z).mp hz
    have hbr : v a d ≤ z d ∧ z d ≤ v b d := by
      by_cases hd : d = i
      · exact hd ▸ ⟨ea.le, eb.ge⟩
      · exact Bool.eq_not_of_ne hd ▸ ⟨ha, hb⟩
    obtain ⟨l, hl, el⟩ := (ih a (hv a)).1
    obtain ⟨h, hh, eh⟩ := (ih b (hv b)).2
    exact ⟨⟨l, mem_biUnion.mpr ⟨a, mem_univ _, hl⟩, el.trans hbr.1⟩,
      h, mem_biUnion.mpr ⟨b, mem_univ _, hh⟩, hbr.2.trans eh⟩

-- Bracketing is preserved by coordinatewise monotone maps. The probabilities need not stay
-- fixed: the reverse implication of the node merge constructs the required new mixture.
private theorem deform (g) {z} (hz : z ∈ payoffs g) (f : Bool → ℝ → ℝ) (hmono : ∀ d, Monotone (f d))
    (hfix : ∀ d x, x ∈ grid g d → f d x = x) : (fun d => f d (z d)) ∈ payoffs g := by
  induction g generalizing z with
  | leaf u =>
    obtain rfl := (leaf_mem u z).mp hz
    exact (leaf_mem _ _).mpr (funext fun d => hfix _ _ (mem_singleton_self _))
  | node i c ih =>
    obtain ⟨v, hv, hm, ⟨a, ea, ha⟩, b, eb, hb⟩ := (mem_payoffs_node i c z).mp hz
    apply (mem_payoffs_node ..).mpr
    exact ⟨fun k d => f d (v k d), fun k => ih k (hv k) (fun d x hx =>
      hfix d x (mem_biUnion.mpr ⟨k, mem_univ _, hx⟩)), fun k => hmono _ (hm k),
      ⟨a, congrArg _ ea, hmono _ ha⟩, b, congrArg _ eb, hmono _ hb⟩

/-- **Elementary grid intervals** consist of singleton endpoints and spans from a grid point to
its successor. At the largest coordinate the latter span is again a singleton.

Source: Littman et al., [DIMACS TR 2006-14](https://archive.dimacs.rutgers.edu/archive/TechnicalReports/TechReports/2006/2006-14.pdf), July 2006, §2, equations (4)–(8) (grid basis); the interval-pair encoding is used here. -/
noncomputable def intervals (G : Finset ℝ) : Finset (ℝ × ℝ) :=
  G.image (fun a => (a, a)) ∪ G.image (fun a => (a,
    if h : (G.filter (a < ·)).Nonempty then (G.filter (a < ·)).min' h else a))

private theorem tile_at (G : Finset ℝ) (z : ℝ) (hl : ∃ a ∈ G, a ≤ z) (hu : ∃ b ∈ G, z ≤ b) :
    ∃ t ∈ intervals G, z ∈ Icc t.1 t.2 ∧ ∀ w ∈ Icc t.1 t.2,
      ∃ f : ℝ → ℝ, Monotone f ∧ (∀ x ∈ G, f x = x) ∧ f z = w := by
  classical
  by_cases hz : z ∈ G
  · refine ⟨(z, z), mem_union_left _ (mem_image_of_mem _ hz), ⟨le_rfl, le_rfl⟩, ?_⟩
    exact fun w hw => ⟨id, monotone_id, fun _ _ => rfl, le_antisymm hw.1 hw.2⟩
  obtain ⟨a₀, ha₀, el⟩ := hl
  obtain ⟨b₀, hb₀, eu⟩ := hu
  let L := G.filter (· ≤ z)
  have hL : L.Nonempty := ⟨a₀, mem_filter.mpr ⟨ha₀, el⟩⟩
  let a := L.max' hL
  obtain ⟨haG, haz⟩ := mem_filter.mp (L.max'_mem hL)
  have haz' : a < z := lt_of_le_of_ne haz (fun e => hz (e ▸ haG))
  let H := G.filter (a < ·)
  have hH : H.Nonempty := ⟨b₀, mem_filter.mpr ⟨hb₀, haz'.trans_le eu⟩⟩
  let b := H.min' hH
  have hmin (x) (hx : x ∈ G) (hax : a < x) : b ≤ x := H.min'_le x (mem_filter.mpr ⟨hx, hax⟩)
  have hmax (x) (hx : x ∈ G) (hxz : x ≤ z) : x ≤ a := L.le_max' x (mem_filter.mpr ⟨hx, hxz⟩)
  obtain ⟨hbG, hab⟩ := mem_filter.mp (H.min'_mem hH)
  have hzb : z ≤ b := le_of_not_gt (fun e => hab.not_ge (hmax _ hbG e.le))
  have ht : (a, b) ∈ intervals G :=
    mem_union_right _ (mem_image.mpr ⟨a, haG, Prod.ext rfl (dite_eq_left hH)⟩)
  refine ⟨(a, b), ht, ⟨haz, hzb⟩, ?_⟩
  intro w hw
  let f (x : ℝ) := if x < z then min x w else if z < x then max x w else w
  refine ⟨f, ?_, ?_, by simp [f]⟩
  · intro u v huv
    dsimp [f]; split_ifs <;> grind
  · intro x hx
    rcases lt_trichotomy x z with h | rfl | h
    · simp [f, h, min_eq_left ((hmax _ hx h.le).trans hw.1)]
    · exact (hz hx).elim
    · simp [f, h, h.asymm, max_eq_left (hw.2.trans (hmin _ hx (haz'.trans h)))]

/-- **All equilibrium payoffs fit exactly in a quadratic-size union of grid rectangles.** On
a finite two-player perfect-information tree without chance, the entire behavioral SPE payoff
set is the union of a subfamily of the two leaf-coordinate interval grids. At most $4\ell^2$
closed rectangles are needed for $\ell$ leaves; points and line segments are allowed.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html), Revision 1.1 (2010), §5.1, Theorem 5.1.6, pp. 128–129 (representation clause). The explicit bound and coordinate-deformation proof are given here; the cubic running-time clause is not formalized. -/
theorem equilibrium_payoff_rectangles (g : PerfectInfoGame Bool) :
    ∃ R ⊆ intervals (grid g false) ×ˢ intervals (grid g true), R.card ≤ 4 * (leaves g) ^ 2 ∧
      ∀ z, z ∈ payoffs g ↔ ∃ r ∈ R, z false ∈ Icc r.1.1 r.1.2 ∧ z true ∈ Icc r.2.1 r.2.2 := by
  classical
  let B := intervals (grid g false) ×ˢ intervals (grid g true)
  let R := B.filter fun (r : (ℝ × ℝ) × (ℝ × ℝ)) => ∀ w : Bool → ℝ,
    w false ∈ Set.Icc r.1.1 r.1.2 → w true ∈ Set.Icc r.2.1 r.2.2 → w ∈ payoffs g
  have hcard (d) : (intervals (grid g d)).card ≤ 2 * leaves g := calc
    _ ≤ _ := Finset.card_union_le ..
    _ ≤ (grid g d).card + (grid g d).card := Nat.add_le_add card_image_le card_image_le
    _ ≤ _ := by have := grid_card g d; omega
  refine ⟨R, filter_subset .., ?_, fun z => ⟨?_, ?_⟩⟩
  · calc R.card ≤ B.card := card_le_card (filter_subset ..)
         _ ≤ _ := by rw [Finset.card_product]; nlinarith [Nat.mul_le_mul (hcard false) (hcard true)]
  · intro hz
    choose r hr hzr hf using fun d => tile_at (grid g d) (z d) (bounded g hz d).1 (bounded g hz d).2
    refine ⟨(r false, r true), mem_filter.mpr ⟨mem_product.mpr ⟨hr _, hr _⟩, ?_⟩, hzr _, hzr _⟩
    intro w h0 h1
    have hw (d) : w d ∈ Icc (r d).1 (r d).2 := by cases d <;> assumption
    choose f hm hfix he using fun d => hf d (w d) (hw d)
    exact (funext he) ▸ deform g hz f hm hfix
  · rintro ⟨r, hr, h0, h1⟩
    exact (mem_filter.mp hr).2 z h0 h1

end MathlibExt.GameTheory.RectangularSubgamePayoffs
