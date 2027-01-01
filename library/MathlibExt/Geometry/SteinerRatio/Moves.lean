/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SteinerRatio.Cones
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Local replacements of a three-tip or four-tip branch

The surviving part of the branch, the new full-price links and the deferred links
are kept separate. A hit attaches a tip at full price. A gate ending at an outside
terminal defers the link to that terminal. The same plan must work for every subset
of hits. On the four-tip branch, a gate uses the stem from C to the parent once.
-/

@[expose] public section

namespace MathlibExt.Geometry.SteinerRatio

/-- Tips in the three-tip (false) and four-tip (true) cases. -/
def tips (four : Bool) : List Site :=
  if four then [.A, .B, .H, .G] else [.A, .B, .D]

/-- Local edge labels, excluding the additional stem in the four-tip case. -/
def localArms (four : Bool) : List Arm :=
  if four then [.a, .b, .c, .d, .e, .t] else [.a, .b, .c, .d, .e]

/-- Endpoints of an original arm. The fifth arm is CE or DH. -/
def endpoints (four : Bool) : Arm → Site × Site
  | .a => (.O, .A)
  | .b => (.O, .B)
  | .c => (.O, .C)
  | .d => (.C, .D)
  | .e => if four then (.D, .H) else (.C, .E)
  | .t => (.D, .G)

/-- Local arms left in place. -/
def Plan.kept (p : Plan) (four : Bool) :=
  (localArms four).filter fun i => i ∉ p.bill

/-- The four-tip stem survives exactly when there is no gate. -/
def Plan.keepStem (p : Plan) (four : Bool) := four && p.gates.isEmpty

/-- Edges of the original branch that survive, including the stem when applicable. -/
def Plan.survive (p : Plan) (four : Bool) : List (Site × Site) :=
  ((p.kept four).map (endpoints four)) ++ if p.keepStem four then [(.C, .E)] else []

/-- For connectivity alone, tie sites may be joined to one of their number. -/
def tiePairs : List Site → List (Site × Site)
  | [] => []
  | i :: is => is.map fun j => (i, j)

/-- Propagate membership from a list of starting sites along a list of pairs. -/
def spread (es : List (Site × Site)) (s : List Site) : List Site :=
  es.foldl (fun t e => if e.1 ∈ t ∨ e.2 ∈ t then e.1 :: e.2 :: t else t) s

/-- Three passes along the listed edges, used only as a sufficient reachability test. -/
def reached (es : List (Site × Site)) (s : List Site) : List Site :=
  spread es (spread es (spread es s))

private theorem spread_sound {P : Site → Prop} (es : List (Site × Site))
    (he : ∀ e ∈ es, P e.1 ↔ P e.2) (s : List Site) (hs : ∀ i ∈ s, P i) :
    ∀ i ∈ spread es s, P i := by
  induction es generalizing s with
  | nil => exact hs
  | cons e es ih =>
    refine ih (fun x hx => he x (List.mem_cons_of_mem _ hx)) _ ?_
    dsimp
    split
    · rename_i h
      have a := he e List.mem_cons_self
      have b : P e.1 := h.elim (hs e.1) fun h' => a.mpr (hs e.2 h')
      simpa only [List.forall_mem_cons] using And.intro b (And.intro (a.mp b) hs)
    · exact hs

/-- Any property of the starting sites preserved across every listed pair holds
at every site returned by the three passes. -/
theorem reached_sound {P : Site → Prop} {es : List (Site × Site)} {s : List Site}
    (he : ∀ e ∈ es, P e.1 ↔ P e.2) (hs : ∀ i ∈ s, P i) :
    ∀ i ∈ reached es s, P i :=
  spread_sound es he _ (spread_sound es he _ (spread_sound es he s hs))

/-- Local tips required before restoring the deferred edges. -/
def Plan.required (p : Plan) (four : Bool) (hits : List Gate) : List Site :=
  (tips four).filter fun i =>
    i ∈ reached (p.survive four ++ tiePairs p.tie) (.E :: hits.map Prod.fst)

/-- The incidence checks for all gate outcomes. The bill must partition the original
arms, the deferred pairs and anchors must be terminal sites, and each choice of hits
must omit a tip while allowing recovery of all tips. Four tips allow at most one gate
and exclude the virtual site E from the tie. -/
def Plan.valid (p : Plan) (four : Bool) : Bool :=
  (p.kept four ++ p.bill).isPerm (localArms four) &&
  p.pay.all (fun e => decide (e.1 ∈ tips four ∧ e.2 ∈ tips four)) &&
  p.gates.all (fun g => decide (g.1 ∈ tips four ∧ g.2.1 = if four then .C else .E)) &&
  (!four || decide (p.gates.length ≤ 1 ∧ Site.E ∉ p.tie)) &&
  p.gates.sublists.all fun hits =>
    let k := p.required four hits
    let misses := p.gates.filter fun g => g ∉ hits
    decide (k.length < (tips four).length) &&
      (tips four).all (fun i => decide (i ∈ reached p.pay (k ++ misses.map Prod.fst)))

/-- For every anchor `x`, either choice of side and every pair of nonnegative ray parameters,
there exist a hit flag `hit` and an endpoint `q` satisfying `outside hit q`. The distance
from `x` to `q`, weighted by 250 for a hit and 206 otherwise, is at most the charge for
`x - parent` with those parameters and the two directions on that side in frame `f`. -/
def Offers (f : Frame) (parent : Plane) (outside : Bool → Plane → Prop) : Prop :=
  ∀ (x : Plane) (side : Bool) (a b : ℝ), 0 ≤ a → 0 ≤ b →
    ∃ (hit : Bool) (q : Plane), outside hit q ∧
      (if hit then 250 else 206 : ℝ) * ‖x - q‖ ≤
        charge (x - parent) (f.atInt (dirs side).1) (f.atInt (dirs side).2) a b

/-- Full-price links from the tie sites and the anchors whose barriers hit. -/
def Plan.full (p : Plan) (x : Site → Plane) (j : Plane) (hits : List Gate) (q : Gate → Plane) :=
  (p.tie.map fun i => (x i, j)) ++ hits.map fun g => (x g.1, q g)

/-- Terminal pairs and the attachments of anchors whose barriers did not hit. -/
def Plan.deferred (p : Plan) (x : Site → Plane) (hits : List Gate) (q : Gate → Plane) :=
  (p.pay.map fun e => (x e.1, x e.2)) ++
    (p.gates.filter fun g => g ∉ hits).map fun g => (x g.1, q g)

/-- Sum of Euclidean lengths of a list of links. -/
noncomputable def linkCost (es : List (Plane × Plane)) :=
  (es.map fun e => ‖e.1 - e.2‖).sum

/-- The plan passes the incidence checks and admits a junction `j`, a sublist `hits` of
its gates and attachment points `q` satisfying `outside (decide (g ∈ hits)) (q g)` for
each gate `g` in the plan. The full link length weighted by 250 plus the deferred link
length weighted by 206 is at most 250 times the budget. The budget is the sum of the
billed arm lengths, plus the distance from `C` to the parent exactly when there are
four tips and at least one gate. -/
def Move (four : Bool) (f : Frame) (l : Arm → ℝ) (parent : Plane)
    (outside : Bool → Plane → Prop) (p : Plan) : Prop :=
  p.valid four = true ∧ ∃ (j : Plane) (hits : List Gate) (q : Gate → Plane),
    hits.Sublist p.gates ∧ (∀ g ∈ p.gates, outside (decide (g ∈ hits)) (q g)) ∧
    250 * linkCost (p.full (f.pos l) j hits q) +
      206 * linkCost (p.deferred (f.pos l) hits q) ≤
    250 * ((p.bill.map l).sum +
      if four && !p.gates.isEmpty then ‖f.pos l .C - parent‖ else 0)

private theorem charge_shift (x z d e : Plane) (a b : ℝ) :
    charge (x + z) d e a b ≤ charge x d e a b + 250 * ‖z‖ := by
  unfold charge
  rw [add_sub_right_comm, add_sub_right_comm x z (b • e)]
  refine max_le ?_ (max_le ?_ ?_)
  · apply le_trans _ (add_le_add_left (le_max_left ..) _)
    linarith [norm_add_le x z, norm_nonneg z]
  · apply le_trans _ (add_le_add_left ((le_max_left ..).trans (le_max_right ..)) _)
    linarith [norm_add_le (x - a • d) z]
  · apply le_trans _ (add_le_add_left ((le_max_right ..).trans (le_max_right ..)) _)
    linarith [norm_add_le (x - b • e) z]

private theorem gate_sum (p : Plan) (x : Site → Plane) (j : Plane) (hit : Gate → Bool)
    (q : Gate → Plane) :
    let hits := p.gates.filter hit
    250 * linkCost (p.full x j hits q) + 206 * linkCost (p.deferred x hits q) =
      (p.pay.map fun e => 206 * ‖x e.1 - x e.2‖).sum +
      (p.tie.map fun i => 250 * ‖x i - j‖).sum +
      (p.gates.map fun g => (if hit g then 250 else 206 : ℝ) * ‖x g.1 - q g‖).sum := by
  have h : (p.gates.filter fun g => decide (g ∉ p.gates.filter hit)) =
      p.gates.filter fun g => !hit g := by
    apply List.filter_congr
    intro g hg
    simp [hg]
  dsimp only [Plan.full, Plan.deferred, linkCost]
  rw [h, ← ((List.filter_append_perm hit p.gates).map
    (fun g => (if hit g then 250 else 206 : ℝ) * ‖x g.1 - q g‖)).sum_eq]
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def]
  have ha : ((p.gates.filter hit).map fun g =>
      (if hit g then 250 else 206 : ℝ) * ‖x g.1 - q g‖) =
      (p.gates.filter hit).map fun g => 250 * ‖x g.1 - q g‖ :=
    List.map_congr_left fun g hg => by rw [ite_eq_left (List.mem_filter.mp hg).2]
  have hb : ((p.gates.filter fun g => !hit g).map fun g =>
      (if hit g then 250 else 206 : ℝ) * ‖x g.1 - q g‖) =
      (p.gates.filter fun g => !hit g).map fun g => 206 * ‖x g.1 - q g‖ :=
    List.map_congr_left fun g hg => by
      rw [ite_eq_right (by simpa using (List.mem_filter.mp hg).2)]
  rw [ha, hb]
  simp only [List.sum_map_mul_left]
  ring

/-- Suppose every listed plan passes the incidence checks, outside attachments are available
as in `Offers`, and for three tips the parent is site `E`. If some listed plan has a feasible
witness within its budget, then some listed plan realizes a move. -/
theorem affordable_move {four : Bool} {f : Frame} {ps : List Plan} {l : Arm → ℝ}
    {parent : Plane} {outside : Bool → Plane → Prop}
    (valid : ps.all (fun p => p.valid four) = true) (hp : four = false → f.pos l .E = parent)
    (ho : Offers f parent outside) (ha : Affordable f ps l) :
    ∃ p ∈ ps, Move four f l parent outside p := by
  obtain ⟨p, hm, u, hu, hgap⟩ := ha
  have hv := List.all_eq_true.mp valid p hm
  refine ⟨p, hm, hv, ?_⟩
  simp only [Plan.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true'] at hv
  obtain ⟨⟨⟨⟨_, _⟩, bases⟩, size⟩, _⟩ := hv
  let x := f.pos l
  choose hit q hq hb using fun g : Gate =>
    ho (x g.1) g.2.2 (u.2 g).1 (u.2 g).2 (hu g).1 (hu g).2
  refine ⟨u.1, p.gates.filter hit, q, List.filter_sublist, ?_, ?_⟩
  · intro g hg
    simpa [List.mem_filter, hg] using hq g
  let z := if four then x .C - parent else 0
  have hcost (g : Gate) (hg : g ∈ p.gates) :
      (if hit g then 250 else 206 : ℝ) * ‖x g.1 - q g‖ ≤ f.toll x u g + 250 * ‖z‖ := by
    have he : x g.1 - parent = x g.1 - x g.2.1 + z := by
      rw [(bases g hg).2]
      cases four
      · simp [z, x, hp rfl]
      · simp [z]
    apply (hb g).trans
    rw [he]
    exact charge_shift ..
  have hs : (p.gates.map fun _ => 250 * ‖z‖).sum =
      250 * (if four && !p.gates.isEmpty then ‖x .C - parent‖ else 0) := by
    cases four
    · simp [z]
    · simp only [Bool.true_eq_false, false_or] at size
      replace size := size.1
      cases h : p.gates with
      | nil => simp
      | cons g gs =>
        have hg : gs = [] := by simpa [h] using size
        simp [hg, z]
  have ht := List.sum_le_sum hcost
  rw [List.sum_map_add, hs] at ht
  rw [gate_sum]
  dsimp only [Frame.gap] at hgap
  dsimp only [x] at ht
  linarith only [ht, hgap]

/-- Suppose every listed plan passes the incidence checks, outside attachments are available
as in `Offers`, and for three tips the parent is site `E`. If the mixture passes `checkLeaf`
on the listed rays and the arm lengths are a nonnegative combination of those rays, then
some listed plan realizes a move. -/
theorem move_of_leaf {four : Bool} {f : Frame} {ps : List Plan} {l : Arm → ℝ}
    {parent : Plane} {outside : Bool → Plane → Prop} {r : Rays} {w : List (ℕ × ℕ)}
    (valid : ps.all (fun p => p.valid four) = true) (hp : four = false → f.pos l .E = parent)
    (ho : Offers f parent outside) (h : checkLeaf ps r w = true) (hl : InCone r l) :
    ∃ p ∈ ps, Move four f l parent outside p :=
  affordable_move valid hp ho (affordable_of_leaf f h hl)

/-- Every listed three-tip plan satisfies the incidence checks, including all
subsets of hits among its gates. -/
theorem three_valid : threePlans.all (fun p => p.valid false) = true := by decide +kernel

/-- Every listed four-tip plan satisfies the incidence checks, including the
restriction to at most one gate. -/
theorem four_valid : fourPlans.all (fun p => p.valid true) = true := by decide +kernel

end MathlibExt.Geometry.SteinerRatio
