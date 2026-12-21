/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.VariationGraphLiStephens
public import CSLibExt.Bioinformatics.Assembly.BidirectedDeBruijn
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Ring

/-!
# Relabeling haplotype mosaics on a variation graph

Rosen, Eizenga and Paten, *Modelling haplotypes with respect to reference cohort variation
graphs*, Bioinformatics 33 (2017), i118–i123, Sections 2.1–2.5. We use the mosaic, left-maximal
class, base-pair likelihood and two-sum forward recurrence of `VariationGraphLiStephens`.

`relabelMosaic` implements Claim 1 without enumerating mosaics or selecting a bijection by
cardinality. Working backwards from two occurrences of the final node, it swaps the two aligned
reference positions on each matched node, at every base pair of that node. Before the longest
common matching suffix it does nothing. At its left boundary neither swapped position has a
matching predecessor. This is why a switch at that boundary cannot become a continuation.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.PopulationGenetics.LiStephensVariationGraph

open Domains.Biology.PopulationGenetics.VariationGraphLiStephens
open Cslib.Bioinformatics.Assembly.BidirectedDeBruijn (rc dnaComplement)
open Finset

/-- A variation graph on nodes `V` has nonempty DNA words and a symmetric edge relation on pairs
of node sides (`false` for 5′, `true` for 3′). Self-loops are allowed. Source: Rosen, Eizenga
and Paten (2017), §2.1; the Boolean side convention is used here. -/
structure VariationGraph (V : Type*) where
  /-- The forward DNA word at each node. Source: Rosen, Eizenga and Paten (2017), §2.1. -/
  label : V → List (Fin 4)
  /-- No node label is empty, the positive-length convention used here for §2.2 of Rosen,
  Eizenga and Paten (2017). -/
  nonempty_label : ∀ v, label v ≠ []
  /-- An edge joins the specified pair of sides. Source: Rosen, Eizenga and Paten (2017), §2.1. -/
  edge : V × Bool → V × Bool → Prop
  /-- Edges between sides can be traversed in either direction. Source: Rosen, Eizenga and
  Paten (2017), §2.1. -/
  edge_symm : ∀ u v, edge u v → edge v u

variable {V ι : Type*}

/-- For a variation graph `G`, its finite paths are lists of oriented nodes such that each exit
side is adjacent to the next entry side. The bit records the entry side; the empty path is
allowed. Source: Rosen, Eizenga and Paten (2017), §§2.1–2.2, with this list convention. -/
def VariationGraph.Path (G : VariationGraph V) :=
  {p : List (V × Bool) // p.IsChain fun u v => G.edge (u.1, !u.2) v}

/-- For a finite oriented path in `G`, concatenate its labels, reverse-complementing those entered
on the 3′ side. Source: Rosen, Eizenga and Paten (2017), §2.2, the spelling $\mathrm{seq}(h)$. -/
def VariationGraph.spell (G : VariationGraph V) (p : G.Path) : List (Fin 4) :=
  p.val.flatMap fun v => if v.2 then rc dnaComplement (G.label v.1) else G.label v.1

variable [DecidableEq V] [Fintype ι] [DecidableEq ι]
variable (H : ι → List V) (h : ℕ → V) (len : V → ℕ)

private def canExtend (u : V) (s : Pos H) : Prop :=
  0 < s.2.val ∧ nodeAt H (prevPos H s) = some u

private instance (u : V) (s : Pos H) : Decidable (canExtend H u s) := by
  unfold canExtend
  infer_instance

private def predOn (u : V) (s : Pos H) : Option (Pos H) :=
  if canExtend H u s then some (prevPos H s) else none

omit [DecidableEq ι] in
private theorem continues_iff {u : V} {x y : Pos H} (hx : nodeAt H x = some u) :
    Continues H true x y ↔ predOn H u y = some x := by
  have aux : Continues H true x y ↔ 0 < y.2.val ∧ prevPos H y = x := by
    simp only [Continues, prevPos, Prod.ext_iff, Fin.ext_iff]
    constructor
    · rintro ⟨hp, hk⟩
      exact ⟨by omega, hp, by omega⟩
    · rintro ⟨hk, hp, he⟩
      exact ⟨hp, by omega⟩
  rw [aux]
  simp only [predOn, canExtend]
  split_ifs with he
  · simp [he.1]
  · simp only [iff_false]
    rintro ⟨hy, hyx⟩
    exact he ⟨hy, hyx ▸ hx⟩

omit [DecidableEq ι] in
private theorem predOn_unique {u : V} {x y z : Pos H}
    (hy : predOn H u y = some x) (hz : predOn H u z = some x) : y = z := by
  obtain ⟨p, k⟩ := y
  obtain ⟨q, l⟩ := z
  unfold predOn at hy hz
  split at hy
  next h₁ =>
    split at hz
    next h₂ =>
      have he := (Option.some.inj hy).trans (Option.some.inj hz).symm
      have hk : 0 < k.val := h₁.1
      have hl : 0 < l.val := h₂.1
      simp only [prevPos, Prod.ext_iff, Fin.ext_iff] at he ⊢
      exact ⟨he.1, by omega⟩
    next => contradiction
  next => contradiction

private theorem predOn_swap {u : V} {s t : Pos H} {p q : Pos H}
    (hs : predOn H u s = some p) (ht : predOn H u t = some q) (y : Pos H) :
    predOn H u (Equiv.swap s t y) = (predOn H u y).map (Equiv.swap p q) := by
  by_cases hys : y = s
  · subst y
    simp [hs, ht]
  by_cases hyt : y = t
  · subst y
    simp [hs, ht]
  rw [Equiv.swap_apply_of_ne_of_ne hys hyt]
  cases hy : predOn H u y with
  | none => rfl
  | some z =>
    have hp : z ≠ p := fun hz => hys (predOn_unique H (hz ▸ hy) hs)
    have hq : z ≠ q := fun hz => hyt (predOn_unique H (hz ▸ hy) ht)
    simp [hp, hq, Equiv.swap_apply_of_ne_of_ne]

omit [DecidableEq V] in
private theorem node_swap {s t : Pos H} (hst : nodeAt H s = nodeAt H t) (x : Pos H) :
    nodeAt H (Equiv.swap s t x) = nodeAt H x := by
  by_cases hs : x = s
  · simp [hs, hst]
  by_cases ht : x = t
  · simp [ht, hst]
  rw [Equiv.swap_apply_of_ne_of_ne hs ht]

/-- A permutation on every node layer, preserving the colors and the continuation edges. -/
private structure Layers (b : ℕ) where
  perm : ℕ → Equiv.Perm (Pos H)
  invol : ∀ i, Function.Involutive (perm i)
  color : ∀ i x, nodeAt H (perm i x) = nodeAt H x
  boundary : ∀ i < b, ∀ x y, nodeAt H x = some (h i) →
    (Continues H true (perm i x) (perm (i + 1) y) ↔ Continues H true x y)

private def idLayers (b : ℕ) : Layers H h b :=
  ⟨fun _ => Equiv.refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => Iff.rfl⟩

private def push {b : ℕ} (L : Layers H h b) (s t : Pos H) (hst : nodeAt H s = nodeAt H t)
    (hb : ∀ x y, nodeAt H x = some (h b) →
      (Continues H true (L.perm b x) (Equiv.swap s t y) ↔ Continues H true x y)) :
    {L' : Layers H h (b + 1) // L'.perm (b + 1) = Equiv.swap s t} := by
  let f (i : ℕ) := if i = b + 1 then Equiv.swap s t else L.perm i
  refine ⟨⟨f, ?_, ?_, ?_⟩, by simp [f]⟩
  · intro i x
    by_cases hi : i = b + 1 <;> simp [f, hi, L.invol i x]
  · intro i x
    by_cases hi : i = b + 1 <;> simp [f, hi, node_swap H hst, L.color]
  · intro i hi x y hx
    by_cases heb : i = b
    · subst i
      simpa [f] using hb x y hx
    · have hi' : i < b := by omega
      simpa [f, show i ≠ b + 1 by omega, heb] using L.boundary i hi' x y hx

omit [DecidableEq ι] in
private theorem start_le (b : ℕ) (s : Pos H) : classOf H h b s ≤ b := by
  induction b generalizing s with
  | zero => rfl
  | succ b ih =>
    rw [classOf]
    split <;> first | exact (ih _).trans (Nat.le_succ _) | exact le_rfl

private def swapLayers : ∀ (b : ℕ) (s t : Pos H), nodeAt H s = nodeAt H t →
    classOf H h b s = classOf H h b t →
      {L : Layers H h b // L.perm b = Equiv.swap s t}
  | 0, s, t, hn, _ =>
    ⟨⟨fun _ => Equiv.swap s t, fun _ x => by simp, fun _ => node_swap H hn,
      fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩, rfl⟩
  | b + 1, s, t, hn, hc => by
    change (if canExtend H (h b) s then _ else _) =
      (if canExtend H (h b) t then _ else _) at hc
    by_cases hs : canExtend H (h b) s <;> by_cases ht : canExtend H (h b) t
    · simp only [hs, ht, ↓reduceIte] at hc
      let old := swapLayers b (prevPos H s) (prevPos H t) (hs.2.trans ht.2.symm) hc
      refine push H h old.val s t hn fun x y hx => ?_
      rw [continues_iff H ((old.val.color b x).trans hx), continues_iff H hx, old.property,
        predOn_swap H (p := prevPos H s) (q := prevPos H t)
          (by simp [predOn, hs]) (by simp [predOn, ht])]
      cases predOn H (h b) y <;> simp
    · simp only [hs, ht, ↓reduceIte] at hc
      have := start_le H h b (prevPos H s)
      omega
    · simp only [hs, ht, ↓reduceIte] at hc
      have := start_le H h b (prevPos H t)
      omega
    · refine push H h (idLayers H h b) s t hn fun x y hx => ?_
      change Continues H true x (Equiv.swap s t y) ↔ Continues H true x y
      rw [continues_iff H hx, continues_iff H hx]
      by_cases hys : y = s
      · simp [hys, predOn, hs, ht]
      by_cases hyt : y = t
      · simp [hyt, predOn, hs, ht]
      rw [Equiv.swap_apply_of_ne_of_ne hys hyt]

/-- The node index of base pair `t` in the expanded prefix. -/
private def site : ℕ → ℕ → ℕ
  | 0, _ => 0
  | b + 1, t => if t ≤ (baseSteps h len b).length then site b t else b + 1

omit [DecidableEq V] in
private theorem site_zero (b : ℕ) : site h len b 0 = 0 := by
  induction b <;> simp [site, *]

omit [DecidableEq V] in
private theorem site_last (b : ℕ) : site h len b (baseSteps h len b).length = b := by
  cases b <;> simp [site, baseSteps]

omit [DecidableEq V] in
private theorem site_le (b t : ℕ) : site h len b t ≤ b := by
  induction b <;> simp only [site]
  · rfl
  · split <;> omega

omit [DecidableEq V] in
private theorem site_step (b t : ℕ) (ht : t < (baseSteps h len b).length) :
    let st := (baseSteps h len b)[t]
    st.1 = h (site h len b (t + 1)) ∧
      site h len b (t + 1) = site h len b t + (if st.2 then 1 else 0) := by
  induction b with
  | zero => simp [baseSteps, site]
  | succ b ih =>
    let k := (baseSteps h len b).length
    by_cases hlt : t < k
    · have h₁ : t + 1 ≤ (baseSteps h len b).length := hlt
      have h₂ : t ≤ (baseSteps h len b).length := Nat.le_of_lt hlt
      simpa only [baseSteps, List.getElem_append_left hlt, site, h₁, h₂, ↓reduceIte] using ih hlt
    · obtain rfl | hgt := eq_or_lt_of_le (Nat.le_of_not_gt hlt)
      · simp [baseSteps, site, k, site_last, List.getElem_append_right]
      · have hcut : (baseSteps h len b).length ≤ t := by omega
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ t by omega)
        simp only [baseSteps, List.getElem_append_right hcut, site,
          show ¬ t + 1 ≤ (baseSteps h len b).length by omega,
          show ¬ t ≤ (baseSteps h len b).length by omega, ↓reduceIte]
        generalize_proofs
        simp [show t - (baseSteps h len b).length = j + 1 by omega]

private def act {b : ℕ} (L : Layers H h b)
    (x : Fin ((baseSteps h len b).length + 1) → Pos H) (t : Fin ((baseSteps h len b).length + 1)) :=
  L.perm (site h len b t) (x t)

omit [DecidableEq V] [DecidableEq ι] in
private theorem color_at {b : ℕ} {x : Fin ((baseSteps h len b).length + 1) → Pos H}
    (hx : IsMosaic H h len b x) (t : Fin ((baseSteps h len b).length + 1)) :
    nodeAt H (x t) = some (h (site h len b t)) := by
  refine Fin.cases (by simpa [site_zero] using hx.1) ?_ t
  intro i
  simpa [(site_step h len b i i.isLt).1] using hx.2 i

omit [DecidableEq V] in
private theorem count_act {b : ℕ} (L : Layers H h b)
    {x : Fin ((baseSteps h len b).length + 1) → Pos H} (hx : IsMosaic H h len b x) :
    recombinations H h len b (act H h len L x) = recombinations H h len b x := by
  unfold recombinations
  apply congrArg card
  apply filter_congr
  intro t _
  apply not_congr
  obtain ⟨-, hi⟩ := site_step h len b t t.isLt
  change site h len b (t.val + 1) = site h len b t.val +
    (if (baseSteps h len b)[t].2 then 1 else 0) at hi
  cases hc : (baseSteps h len b)[t].2 with
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hi
    simp [Continues, act, hi]
  | true =>
    simp only [hc, ↓reduceIte] at hi
    have hle := site_le h len b (t.val + 1)
    simpa only [act, Fin.val_castSucc, Fin.val_succ, hi] using
      L.boundary (site h len b t) (by omega) (x t.castSucc) (x t.succ) (color_at H h len hx _)

private theorem act_ending {b : ℕ} (L : Layers H h b) {s t : Pos H}
    (hl : L.perm b s = t) {x : Fin ((baseSteps h len b).length + 1) → Pos H}
    (hx : x ∈ endingAt H h len b s) : act H h len L x ∈ endingAt H h len b t := by
  simp only [endingAt, mosaics, mem_filter, mem_univ, true_and] at hx ⊢
  obtain ⟨⟨h₀, hstep⟩, hend⟩ := hx
  exact ⟨⟨(L.color _ _).trans h₀, fun i => (L.color _ _).trans (hstep i)⟩,
    by simpa only [act, Fin.val_last, site_last, hend] using hl⟩

private def layersOfClass {a b : ℕ} {s t : Pos H} (hs : s ∈ classSet H h a b)
    (ht : t ∈ classSet H h a b) :=
  let p := (mem_classSet_iff H h).1 hs
  let q := (mem_classSet_iff H h).1 ht
  swapLayers H h b s t (p.1.trans q.1.symm) (p.2.trans q.2.symm)

/-- For a finite indexed cohort `H` of lists of decidably comparable oriented nodes, query nodes
`h`, label lengths `len` (zero counts as one), and occurrences $s, t \in S^a_b$, this equivalence
swaps the aligned copies of their left-maximal interval at every base pair, giving a bijection
from mosaics of prefix `b` ending at `s` to those ending at `t`. Cohort indices have decidable
equality; repeated paths and visits are allowed. Source: Rosen, Eizenga and Paten (2017), §2.3,
Claim 1; the layerwise involution is constructed here. -/
@[no_expose] def relabelMosaic {a b : ℕ} {s t : Pos H} (hs : s ∈ classSet H h a b)
    (ht : t ∈ classSet H h a b) : endingAt H h len b s ≃ endingAt H h len b t :=
  let L := layersOfClass H h hs ht
  { toFun := fun x => ⟨act H h len L.val x.val,
      act_ending H h len L.val (by rw [L.property]; simp) x.property⟩
    invFun := fun y => ⟨act H h len L.val y.val,
      act_ending H h len L.val (by rw [L.property]; simp) y.property⟩
    left_inv := fun _ => Subtype.ext (funext fun _ => L.val.invol _ _)
    right_inv := fun _ => Subtype.ext (funext fun _ => L.val.invol _ _) }

/-- For a finite indexed cohort `H` with decidable index and node equality, arbitrary query
`h`, label lengths `len` (zero counts as one), two occurrences $s, t \in S^a_b$ and any mosaic of
prefix `b` ending at `s`, `relabelMosaic` preserves its number of recombinations. Source:
Rosen, Eizenga and Paten (2017), §2.3, Claim 1; proved here for the explicit relabeling. -/
theorem recombinations_relabelMosaic {a b : ℕ} {s t : Pos H} (hs : s ∈ classSet H h a b)
    (ht : t ∈ classSet H h a b) (x : endingAt H h len b s) :
    recombinations H h len b (relabelMosaic H h len hs ht x).val =
      recombinations H h len b x.val := by
  apply count_act
  exact (mem_filter.1 (mem_filter.1 x.property).1).2

/-- For a finite cohort with decidable node and index equality, arbitrary query and label
lengths (zero counts as one), occurrences $s, t \in S^a_b$, and any `ρ` in a commutative semiring,
the two ending-position sums of $\rho^{R(x)}$ agree. Source: Rosen, Eizenga and Paten (2017),
§2.3, Corollary 1; the semiring version follows here by reindexing the explicit bijection. -/
theorem prefixWeight_eq_by_relabel {R : Type*} [CommSemiring R] (ρ : R) {a b : ℕ}
    {s t : Pos H} (hs : s ∈ classSet H h a b) (ht : t ∈ classSet H h a b) :
    prefixWeight H h len ρ b s = prefixWeight H h len ρ b t := by
  have e := (relabelMosaic H h len hs ht).sum_comp
    (fun y => ρ ^ recombinations H h len b y.val)
  simp only [recombinations_relabelMosaic] at e
  unfold prefixWeight
  rw [← sum_attach (endingAt H h len b s), ← sum_attach (endingAt H h len b t)]
  exact e

/-- For a finite cohort with decidable node equality, query `h`, label lengths `len`,
node `b`, a field weight `ρ`, and a previous weight table `v`, compute the row at $b+1$ from
two shared sums: the total previous weight and the weight of the continuing occurrences.
With `w` occurrences on the new node and $n = \mathrm{len}(h(b+1)) - 1$, use the factors
$f_s = (1+(w-1)\rho)^n$ and $f_t = (1-\rho)^n$. Division is totalized at zero; `forwardRow_correct`
requires $w \ne 0$ in the field. Source: Rosen, Eizenga and Paten (2017), §2.3, Eqs. (6)–(8).
Printed Eq. (6) applies the old-class indicator to the whole correction. In the recurrence
derived here from mosaic weights, the indicator applies only to $f_t \, v(a)$: the continuing-sum
term $(1-\rho) \, \frac{f_s - f_t}{w} \, \mathrm{continuing}$ remains for a new class $a = b+1$. -/
def forwardRow {F : Type*} [Field F] (ρ : F) (b : ℕ) (v : ℕ → F) : ℕ → F :=
  let w : F := (positionsOn H (h (b + 1))).card
  let n := len (h (b + 1)) - 1
  let fs := (1 + (w - 1) * ρ) ^ n
  let ft := (1 - ρ) ^ n
  let total := ∑ a ∈ activeClasses H h b, ((classSet H h a b).card : F) * v a
  let continuing := ∑ a ∈ activeClasses H h b, ((classSet H h a (b + 1)).card : F) * v a
  fun a => ρ * fs * total + (1 - ρ) *
    ((if a = b + 1 then 0 else ft * v a) + ((fs - ft) / w) * continuing)

omit [DecidableEq ι] in
/-- For a finite cohort with decidable node equality, query `h`, label lengths `len`,
field weight `ρ`, and node `b`, if the number of occurrences of $h(b+1)$ is nonzero in the
field, applying `forwardRow` to `classWeight` at `b` gives the entire row at $b+1$. Source:
Rosen, Eizenga and Paten (2017), §2.3, Eqs. (6)–(8). Unlike printed Eq. (6), whose indicator
multiplies the whole correction, the equality derived here retains the continuing-sum correction
for the newly started class $a = b+1$; only its prior-class contribution is omitted. -/
theorem forwardRow_correct {F : Type*} [Field F] (ρ : F) (b : ℕ)
    (hw : ((positionsOn H (h (b + 1))).card : F) ≠ 0) :
    forwardRow H h len ρ b (classWeight H h len ρ b) = classWeight H h len ρ (b + 1) := by
  funext a
  unfold forwardRow
  conv_rhs => rw [classWeight]
  rw [MathlibExt.Probability.InhomogeneousPathSums.switchCoeff_eq_div ρ _ _ hw, ← sum_add_distrib]
  have hsum : ∀ i : ℕ, ((classSet H h i (b + 1)).card : F) * classWeight H h len ρ b i +
      (((classSet H h i b).card : F) - (classSet H h i (b + 1)).card) * classWeight H h len ρ b i =
      ((classSet H h i b).card : F) * classWeight H h len ρ b i := fun i => by ring
  simp only [hsum, show (1 : F) + (((positionsOn H (h (b + 1))).card : F) - 1) * ρ =
    1 - ρ + (positionsOn H (h (b + 1))).card * ρ by ring]
  split_ifs <;> simp_all

/-- For a graph `G` on decidably comparable nodes, a finite family `C` of graph paths with
decidable index equality (copies counted separately), a query path `p`, a node index `b` in
`p`, and ring weight `πr`, return the recombination likelihood of the nonempty prefix through
`b` by summing the individual mosaic weights. Source: Rosen, Eizenga and Paten (2017), §2.2,
Eqs. (1)–(2); arbitrary ring parameters are weights, not necessarily probabilities. -/
def graphLikelihood {R : Type*} [CommRing R] (G : VariationGraph V) (C : ι → G.Path)
    (p : G.Path) (b : Fin p.val.length) (πr : R) : R :=
  likelihood (fun i => (C i).val) (fun j => p.val[j]?.getD p.val[b.val])
    (fun v => (G.label v.1).length) πr b

/-- For a graph `G` on decidably comparable nodes, finite indexed graph paths `C` with decidable
index equality, query path `p`, index $b < |p|$, and `πr` in a field with
$\pi_c = 1 - (|C|-1)\pi_r \ne 0$, the mosaic likelihood of the prefix is both $\pi_c^n$ times the
sum of $(\pi_r/\pi_c)^R$ over its mosaics and $\pi_c^n$ times the sum of the multiplicity-weighted
class recurrence values over its active starts. Here `n` sums the label lengths through `b`. Source:
Rosen, Eizenga and Paten (2017), §§2.2–2.3, Eqs. (3), (5); the specialization to side-labelled graph
paths uses the positive label lengths. -/
theorem graphLikelihood_eq_sums {F : Type*} [Field F] (G : VariationGraph V) (C : ι → G.Path)
    (p : G.Path) (b : Fin p.val.length) (πr : F) (hc : stayProb (Fintype.card ι) πr ≠ 0) :
    let H' := fun i => (C i).val
    let q := fun j : ℕ => p.val[j]?.getD p.val[b.val]
    let l := fun v : V × Bool => (G.label v.1).length
    let πc := stayProb (Fintype.card ι) πr
    let ρ := πr / πc
    let n := ∑ j ∈ range (b.val + 1), l (q j)
    graphLikelihood G C p b πr = πc ^ n * ∑ x ∈ mosaics H' q l b, ρ ^ recombinations H' q l b x ∧
      graphLikelihood G C p b πr = πc ^ n * ∑ a ∈ activeClasses H' q b,
        ((classSet H' q a b).card : F) * classWeight H' q l ρ b a := by
  dsimp only
  rw [← length_baseSteps_add_one (fun i : ℕ => p.val[i]?.getD p.val[b.val])
    (fun v : V × Bool => (G.label v.1).length) b.val
    (fun i _ => List.length_pos_iff.mpr (G.nonempty_label _))]
  exact ⟨likelihood_eq_mul_sum _ _ _ _ _ hc, likelihood_eq_sum_classWeight _ _ _ _ _ hc⟩

omit [DecidableEq ι] in
/-- For any finite indexed cohort with decidable node equality and node `b` of query `h`,
the number of active left-maximal starts is at most the number of reference *occurrences* of
`h b`. Source: Rosen, Eizenga and Paten (2017), §§2.3–2.4; the occurrence bound, allowing
repeated visits, is derived here. -/
theorem card_active_le_occurrences (b : ℕ) :
    (activeClasses H h b).card ≤ (positionsOn H (h b)).card := by
  classical
  have eq : activeClasses H h b = (positionsOn H (h b)).image (classOf H h b) := by
    ext a
    simp only [activeClasses, mem_filter, mem_range, mem_image, mem_positionsOn]
    constructor
    · rintro ⟨-, s, hs⟩
      exact ⟨s, (mem_classSet_iff H h).1 hs⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨Nat.lt_succ_of_le (start_le H h b s), s, (mem_classSet_iff H h).2 ⟨hs, rfl⟩⟩
  rw [eq]
  exact card_image_le

omit [DecidableEq ι] in
/-- For a finite indexed reference cohort with decidable node equality and query
node `b`, if projection to the haplotype index is injective among occurrences of `h b`
(no member visits this oriented node twice), the number of active starts is at most the
cohort size. Source: Rosen, Eizenga and Paten (2017), §2.3, worst-case class bound; the
single-visit sufficient hypothesis is made explicit and the bound derived here. -/
theorem card_active_le_cohort (b : ℕ)
    (hu : Set.InjOn Prod.fst (↑(positionsOn H (h b)) : Set (Pos H))) :
    (activeClasses H h b).card ≤ Fintype.card ι := by
  classical
  apply (card_active_le_occurrences H h b).trans
  rw [← card_image_of_injOn hu]
  exact card_le_univ _

omit [DecidableEq ι] in
/-- With any finite indexed cohort with decidable node equality and any query `h`, over the
first `n` nodes, one cached-interval extension per active start and one singleton query per
node cost at most $n(m+1)$ queries, where `m` is the maximum active count over these nodes
(zero for no nodes). Source: Rosen, Eizenga and Paten (2017), §2.4; this is a count in their
unit-cost index-query model, not a time bound for enumerating `classSet`. -/
theorem intervalQueryBudget (n : ℕ) :
    ∑ b ∈ range n, ((activeClasses H h b).card + 1) ≤
      n * ((range n).sup (fun b => (activeClasses H h b).card) + 1) := by
  calc _ ≤ ∑ _b ∈ range n, ((range n).sup (fun b => (activeClasses H h b).card) + 1) :=
        sum_le_sum fun _ hb => Nat.add_le_add_right (le_sup hb) 1
    _ = _ := by simp

omit [DecidableEq ι] in
/-- For a finite cohort with decidable node equality, a query `h` and `n` transitions, let `m`
be the maximum number of active starts from node zero through node `n`. Count one visit per
old start for interval extension, two per old start for the shared sums in `forwardRow`, one
singleton query, and one evaluation per new active start. The total is at most $n(4m+1)$.
Source: Rosen, Eizenga and Paten (2017), §§2.3–2.4. The bound derived here counts the prescribed
visits with unit-cost cached queries, tabulated factors and row lookups. `forwardRow` scans
candidate starts via `activeClasses`. This visit count does not prove an end-to-end time bound
for an implementation that maintains cached intervals. -/
theorem forwardVisitBudget (n : ℕ) :
    let m := (range (n + 1)).sup (fun b => (activeClasses H h b).card)
    ∑ b ∈ range n, (3 * (activeClasses H h b).card + 1 + (activeClasses H h (b + 1)).card) ≤
      n * (4 * m + 1) := by
  intro m
  calc _ ≤ ∑ _b ∈ range n, (4 * m + 1) := by
          apply sum_le_sum
          intro b hb
          have hlt := mem_range.1 hb
          have bound (j : ℕ) (hj : j ≤ n) : (activeClasses H h j).card ≤ m :=
            le_sup (f := fun i => (activeClasses H h i).card) (mem_range.2 (Nat.lt_succ_of_le hj))
          have := bound b (by omega)
          have := bound (b + 1) (by omega)
          omega
    _ = _ := by simp

/-- A cached graph positional Burrows–Wheeler search interface for a finite indexed cohort
`H` with decidable node equality. Cursors represent sets of reference endpoints; a singleton
query initializes a cursor, a right extension advances it by one oriented node, and the
half-open interval width gives its multiplicity. Source: Rosen, Eizenga and Paten (2017),
§2.4. The primitive index operations are specified here, not their storage or construction. -/
structure IntervalIndex (I : Type*) where
  /-- Occurrences represented by a cursor, as in Rosen, Eizenga and Paten (2017), §2.4. -/
  entries : I → Finset (Pos H)
  /-- Half-open rank interval for a cursor; convention for the search intervals of §2.4. -/
  bounds : I → ℕ × ℕ
  /-- For every cursor its occurrence count is the right rank minus the left rank, using
  truncated subtraction. Source: Rosen, Eizenga and Paten (2017), §2.4. -/
  width_eq : ∀ c, (bounds c).2 - (bounds c).1 = (entries c).card
  /-- Initial cursor for a single oriented node, after Rosen, Eizenga and Paten (2017), §2.4. -/
  single : V → I
  /-- One cached right-extension operation, after Rosen, Eizenga and Paten (2017), §2.4. -/
  extend : I → V → I
  /-- For each node the singleton query finds precisely its cohort occurrences. Source:
  Rosen, Eizenga and Paten (2017), §2.4, singleton subpath query. -/
  single_spec : ∀ v, entries (single v) = positionsOn H v
  /-- For any cursor and node `v`, a position belongs to the extended cursor exactly when it
  lies on `v`, has positive position index, and its predecessor belongs to the old cursor.
  Source: Rosen, Eizenga and Paten (2017), §2.4; semantic contract for one index extension. -/
  extend_spec : ∀ c v o, o ∈ entries (extend c v) ↔
    nodeAt H o = some v ∧ 0 < o.2.val ∧ prevPos H o ∈ entries c

variable {I : Type*}

/-- For a finite cohort with decidable node equality, an interval index, query `h` and start
`a`, initialize at `h a`; each increment of `d` extends the cached cursor by $h(a+d+1)$.
Source: Rosen, Eizenga and Paten (2017), §2.4, Def. 5 and cached right extensions. -/
def searchInterval (idx : IntervalIndex H I) (a : ℕ) : ℕ → I
  | 0 => idx.single (h a)
  | d + 1 => idx.extend (searchInterval idx a d) (h (a + d + 1))

omit [DecidableEq ι] in
private theorem interval_entries (idx : IntervalIndex H I) (a d : ℕ) (o : Pos H) :
    o ∈ idx.entries (searchInterval H h idx a d) ↔ MatchesBack H h (a + d) d o := by
  induction d generalizing o with
  | zero => simp [searchInterval, idx.single_spec, mem_positionsOn, MatchesBack, nodeAt]
  | succ d ih =>
    rw [searchInterval, idx.extend_spec, ih]
    simp only [MatchesBack, nodeAt, prevPos]
    constructor
    · rintro ⟨hn, hk, -, hd, hm⟩
      refine ⟨by omega, by omega, fun i hi => ?_⟩
      cases i with
      | zero => simpa [Nat.add_assoc] using hn
      | succ i =>
        simpa only [show o.2.val - (i + 1) = o.2.val - 1 - i by omega,
          show a + (d + 1) - (i + 1) = a + d - i by omega] using hm i (by omega)
    · rintro ⟨-, hd, hm⟩
      refine ⟨by simpa [Nat.add_assoc] using hm 0 (by omega), by omega, by omega, by omega,
        fun i hi => ?_⟩
      simpa only [show o.2.val - (i + 1) = o.2.val - 1 - i by omega,
        show a + (d + 1) - (i + 1) = a + d - i by omega] using hm (i + 1) (by omega)

omit [DecidableEq ι] in
/-- For every finite cohort with decidable node equality, valid interval index `idx`, query `h`
and natural start `a` and offset `d`, the width of the cached interval is exactly $J^a_{a+d}$,
counting occurrences, not distinct haplotypes. Source: Rosen, Eizenga and Paten (2017), §2.4,
Definition 5; correctness of repeated extension is derived here from the primitive semantics. -/
theorem intervalWidth_eq_matchCount (idx : IntervalIndex H I) (a d : ℕ) :
    let c := searchInterval H h idx a d
    (idx.bounds c).2 - (idx.bounds c).1 = matchCount H h a (a + d) := by
  dsimp only
  rw [idx.width_eq, matchCount]
  apply congrArg card
  ext o
  simp [interval_entries]

omit [DecidableEq V] [DecidableEq ι] in
private theorem matches_of_le {b d e : ℕ} {o : Pos H} (he : e ≤ d)
    (hm : MatchesBack H h b d o) : MatchesBack H h b e o :=
  ⟨he.trans hm.1, he.trans hm.2.1, fun i hi => hm.2.2 i (hi.trans he)⟩

omit [DecidableEq ι] in
private theorem interval_threshold (idx : IntervalIndex H I) (a b : ℕ) (hab : a ≤ b) (o : Pos H) :
    o ∈ idx.entries (searchInterval H h idx a (b - a)) ↔
      nodeAt H o = some (h b) ∧ classOf H h b o ≤ a := by
  rw [interval_entries, show a + (b - a) = b by omega]
  constructor
  · intro hm
    have hn : nodeAt H o = some (h b) := by simpa [nodeAt] using hm.2.2 0 (Nat.zero_le _)
    have hc := (mem_classSet_iff H h).2 ⟨hn, rfl⟩
    have hmax := (mem_filter.1 hc).2.2.2
    refine ⟨hn, ?_⟩
    by_contra! hlt
    exact hmax ⟨by omega, matches_of_le H h (by have := start_le H h b o; omega) hm⟩
  · rintro ⟨hn, ha⟩
    have hc := (mem_classSet_iff H h).2 ⟨hn, rfl⟩
    exact matches_of_le H h (by omega) (mem_filter.1 hc).2.2.1

omit [DecidableEq ι] in
/-- For any finite cohort with decidable node equality, valid interval index, query `h` and
$a \le b$, either the search from `a` through `b` has no occurrences, or its endpoint set is
already represented by an active start $j \le a$ at `b`. Source: Rosen, Eizenga and Paten (2017),
§2.4; sufficiency of caching one interval per active start is derived here. -/
theorem cachedInterval_represented (idx : IntervalIndex H I) (a b : ℕ) (hab : a ≤ b) :
    (idx.entries (searchInterval H h idx a (b - a))) = ∅ ∨
      ∃ j ∈ activeClasses H h b, j ≤ a ∧ idx.entries (searchInterval H h idx a (b - a)) =
        idx.entries (searchInterval H h idx j (b - j)) := by
  classical
  let S := (activeClasses H h b).filter (· ≤ a)
  have active (o : Pos H) (hn : nodeAt H o = some (h b)) :
      classOf H h b o ∈ activeClasses H h b := mem_filter.2
    ⟨mem_range.2 (Nat.lt_succ_of_le (start_le H h b o)), o, (mem_classSet_iff H h).2 ⟨hn, rfl⟩⟩
  by_cases hs : S.Nonempty
  · obtain ⟨hj, hja⟩ := mem_filter.1 (S.max'_mem hs)
    refine Or.inr ⟨S.max' hs, hj, hja, ?_⟩
    ext o
    rw [interval_threshold H h idx a b hab, interval_threshold H h idx _ b (hja.trans hab)]
    exact ⟨fun ⟨hn, ha⟩ => ⟨hn, S.le_max' _ (mem_filter.2 ⟨active o hn, ha⟩)⟩,
      fun ⟨hn, hem⟩ => ⟨hn, hem.trans hja⟩⟩
  · left
    apply eq_empty_iff_forall_notMem.2
    intro o ho
    obtain ⟨hn, ha⟩ := (interval_threshold H h idx a b hab o).1 ho
    exact hs ⟨_, mem_filter.2 ⟨active o hn, ha⟩⟩

/-- For paths `u,v` in a variation graph and a base-pair cutoff `k`, their words agree outside
one replacement of at most `k` bases on each side, which is either a nontrivial equal-length
substitution or a nonempty insertion or deletion. A short extra traversal around a cycle is
an indel at the level of spelled words. Source: Rosen, Eizenga and Paten (2017), §2.5, short
mutations; this explicit length convention for a supplied alternative site is defined here. -/
def VariationGraph.ShortAllele (G : VariationGraph V) (k : ℕ) (u v : G.Path) : Prop :=
  ∃ l r x y : List (Fin 4), G.spell u = l ++ x ++ r ∧ G.spell v = l ++ y ++ r ∧
    x ≠ y ∧ x.length ≤ k ∧ y.length ≤ k ∧ (x.length = y.length ∨ x = [] ∨ y = [])

/-- For a graph `G`, a set of allowed local allele replacements `sites` (short substitutions,
indels or cycle alternatives specified by the mutation model), node words `u,v`, and cutoff `k`,
this relation means `u` and `v` are concatenations of aligned blocks, each either an unchanged
oriented node or one of the supplied allele pairs satisfying `ShortAllele k`.
The replaced blocks are consumed in order, not overlaid. Source:
Rosen, Eizenga and Paten (2017), §2.5, support restriction; this edit-script encoding of
non-overlap is defined here. -/
def VariationGraph.LocalEdits (G : VariationGraph V) (k : ℕ) (sites : Set (G.Path × G.Path))
    (u v : List (V × Bool)) : Prop :=
  ∃ blocks : List (List (V × Bool) × List (V × Bool)),
    blocks.flatMap Prod.fst = u ∧ blocks.flatMap Prod.snd = v ∧
      ∀ z ∈ blocks, (∃ w, z = ([w], [w])) ∨
        ∃ q ∈ sites, G.ShortAllele k q.1 q.2 ∧ z = (q.1.val, q.2.val)

omit [DecidableEq V] in
open scoped Classical in
/-- Given a graph `G`, an observed path `p`, a recombination probability mass function `r` on
all finite paths of `G`, and a conditional mutation law `μ` on paths, suppose $\mu(q)(p)$
vanishes unless `q` can change to `p` by disjoint replacements from `sites` of at most `k`
bases per allele. The marginal mass of `p` is the sum over all ancestral paths of
$\mu(q)(p) \, r(q)$; masking that sum to allowed edits leaves it unchanged. Source: Rosen,
Eizenga and Paten (2017), §2.5, Eq. (9); the probability-law formulation uses the given
normalized prior, not a normalization assertion for arbitrary mosaic weights. -/
theorem mutationLaw_eq_tsum (G : VariationGraph V) (p : G.Path) (r : PMF G.Path)
    (μ : G.Path → PMF G.Path) (k : ℕ) (sites : Set (G.Path × G.Path))
    (hs : ∀ q, ¬ G.LocalEdits k sites q.val p.val → μ q p = 0) :
    r.bind μ p = ∑' q, μ q p * r q ∧ r.bind μ p =
      ∑' q, if G.LocalEdits k sites q.val p.val then μ q p * r q else 0 := by
  rw [PMF.bind_apply]
  constructor <;> apply tsum_congr <;> intro q
  · exact mul_comm _ _
  · split_ifs with he
    · exact mul_comm _ _
    · rw [hs q he, mul_zero]

open scoped Classical in
/-- In a variation graph on decidably comparable nodes, take a finite reference family `C` with
decidable index equality, an observed path `p`, and a finite set of nonempty candidate ancestor
paths (each indexed by its last node). In a field let the mutation weight `μ` vanish off disjoint
replacements from `sites` of at most `k` bases per allele, let `J` factor as $\mu(q) \, P_r(q)$ with
recombination parameter `πr`, and assume $\pi_c = \mathrm{stayProb}(|C|, \pi_r) \ne 0$. Then summing
`J` gives both the mutation-recombination mixture and the sum over the allowed candidates of
$\mu(q)$ times their compressed class likelihoods. Source: Rosen, Eizenga and Paten (2017), §§2.3,
2.5, Eqs. (5), (9); the finite-support, class-expanded form is derived here. No normalization of
weights is assumed. -/
theorem mutationMarginal_eq_classSum {F : Type*} [Field F] (G : VariationGraph V)
    (C : ι → G.Path) (p : G.Path) (paths : Finset {q : G.Path // 0 < q.val.length})
    (k : ℕ) (sites : Set (G.Path × G.Path)) (μ J : {q : G.Path // 0 < q.val.length} → F)
    (πr : F) (hc : stayProb (Fintype.card ι) πr ≠ 0)
    (hsupp : ∀ q ∈ paths, ¬ G.LocalEdits k sites q.val.val p.val → μ q = 0)
    (hjoint : ∀ q ∈ paths, J q = μ q * graphLikelihood G C q.val
      ⟨q.val.val.length - 1, by have := q.property; omega⟩ πr) :
    (∑ q ∈ paths, J q = ∑ q ∈ paths, μ q * graphLikelihood G C q.val
      ⟨q.val.val.length - 1, by have := q.property; omega⟩ πr) ∧
    ∑ q ∈ paths, J q = ∑ q ∈ paths, if G.LocalEdits k sites q.val.val p.val then
      let b : Fin q.val.val.length := ⟨q.val.val.length - 1, by have := q.property; omega⟩
      let H' := fun i => (C i).val
      let u := fun j : ℕ => q.val.val[j]?.getD q.val.val[b.val]
      let l := fun v : V × Bool => (G.label v.1).length
      let πc := stayProb (Fintype.card ι) πr
      μ q * (πc ^ (∑ i ∈ range (b.val + 1), l (u i)) * ∑ a ∈ activeClasses H' u b,
        ((classSet H' u a b).card : F) * classWeight H' u l (πr / πc) b a)
    else 0 := by
  classical
  refine ⟨sum_congr rfl hjoint, ?_⟩
  apply sum_congr rfl
  intro q hq
  rw [hjoint q hq]
  split_ifs with he
  · rw [(graphLikelihood_eq_sums G C q.val _ πr hc).2]
  · rw [hsupp q hq he, zero_mul]

end Domains.Biology.PopulationGenetics.LiStephensVariationGraph
