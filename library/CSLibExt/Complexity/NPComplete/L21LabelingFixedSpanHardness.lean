/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.L21LabelingFixedSpanDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.IntervalCases

/-!
# Hardness of L(2,1)-labeling with fixed span

`satDec_polyManyOneRed_l21LabelingFixedSpan` factors through monotone 3-SAT. Split each
clause into two not-all-equal constraints with a common reference variable. A pair of stars
with common neighbors supplies complementary signals. Chains of such pairs give a separate
output for each occurrence, even if several literals in a clause coincide. The final star
accepts exactly the mixed triples. At span four its arms are longer than at larger spans.
-/

namespace MetaMathlibExt.Complexity.NPComplete.L21LabelingFixedSpan

open MetaMathlibExt BitstringEncoding Cslib.Logic.LegacyPL
open Cslib.Complexity.PolynomialEncoding

/-! ### Saturated stars -/

private def Gap (K x y : ℕ) : Prop := x ≤ K ∧ y ≤ K ∧ (x + 2 ≤ y ∨ y + 2 ≤ x)

private theorem Gap.symm {K x y : ℕ} (h : Gap K x y) : Gap K y x :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

private structure Star (K z : ℕ) (f : ℕ → ℕ) : Prop where
  gap : ∀ i < K - 1, Gap K z (f i)
  inj : ∀ i < K - 1, ∀ j < K - 1, f i = f j → i = j

variable {K z : ℕ} {f : ℕ → ℕ}

-- At most two labels can be missing at the neighbors of a saturated vertex.
private theorem Star.covers (h : Star K z f) (hk : 4 ≤ K) (a b c : ℕ)
    (ha : a ≤ K) (hb : b ≤ K) (hc : c ≤ K) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h₁ : ∀ i < K - 1, f i ≠ a) (h₂ : ∀ i < K - 1, f i ≠ b) : ∃ i < K - 1, f i = c := by
  classical
  by_contra! hn
  have hs : ({a, b, c} : Finset ℕ) ⊆ Finset.range (K + 1) := by
    simp [Finset.insert_subset_iff, ha, hb, hc]
  have he : K - 1 ≤ (Finset.range (K + 1) \ {a, b, c}).card := by
    rw [← Finset.card_range (K - 1)]
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      simp [Nat.lt_succ_of_le (h.gap i hi').2.1, h₁ i hi', h₂ i hi', hn i hi']
    · exact fun i hi j hj => h.inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
  rw [Finset.card_sdiff_of_subset hs, Finset.card_range] at he
  simp [hab, hac, hbc] at he
  omega

private theorem Star.extreme (h : Star K z f) (hk : 4 ≤ K) : z = 0 ∨ z = K := by
  have hz := (h.gap 0 (by omega)).1
  by_contra! hn
  obtain ⟨i, hi, e⟩ := h.covers hk (z - 1) z (z + 1) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (fun i hi => by have := (h.gap i hi).2.2; omega)
    (fun i hi => by have := (h.gap i hi).2.2; omega)
  have := (h.gap i hi).2.2
  omega

private theorem Star.hit (h : Star K z f) (hk : 4 ≤ K) (c : ℕ) (hc : Gap K z c) :
    ∃ i < K - 1, f i = c := by
  have := h.extreme hk
  unfold Gap at hc
  exact h.covers hk z (if z = 0 then 1 else K - 1) c hc.1 (by split <;> omega) hc.2.1
    (by split <;> omega) (by omega) (by split <;> omega)
    (fun i hi => by have := (h.gap i hi).2.2; omega)
    (fun i hi => by have := (h.gap i hi).2.2; split <;> omega)

-- A true signal has hub label 0 and pin label K - 1. Reflecting the labels negates it.
private def high (K : ℕ) (b : Bool) := if b then 0 else K
private def pin (K : ℕ) (b : Bool) := if b then K - 1 else 1

/-! ### A not-all-equal constraint -/

-- At span four there are six internal vertices per arm. Otherwise each arm has one,
-- and the last neighbor of the root is a leaf.
private def last (K : ℕ) : ℕ := if K = 4 then 5 else 0
private def arity (K : ℕ) : ℕ := if K = 4 then 3 else K - 2

private structure Arm (K : ℕ) (b : Bool) (z : ℕ) (a : ℕ → ℕ) : Prop where
  start : Gap K (pin K b) (a 0)
  source : high K b ≠ a 0
  next : ∀ r < last K, Gap K (a r) (a (r + 1))
  skip : ∀ r, r + 1 < last K → a r ≠ a (r + 2)
  first : 0 < last K → pin K b ≠ a 1
  short : last K = 0 → pin K b ≠ z
  long : ∀ r, r + 1 = last K → a r ≠ z

private structure Fan (K : ℕ) (p : ℕ → Bool) (z : ℕ) (a : ℕ → ℕ → ℕ) : Prop where
  root : Star K z (fun j => a j (last K))
  arm : ∀ j < arity K, Arm K (p j) z (a j)

private def Mixed (p : ℕ → Bool) : Prop := ¬(p 0 = p 1 ∧ p 0 = p 2)

variable {p : ℕ → Bool} {a : ℕ → ℕ → ℕ}

private theorem Gap.reflect {x y : ℕ} (h : Gap K x y) : Gap K (K - x) (K - y) := by
  unfold Gap at *
  omega

private theorem Fan.reflect (h : Fan K p z a) (hk : 4 ≤ K) :
    Fan K (fun j => !p j) (K - z) (fun j r => K - a j r) := by
  have hb (j) (hj : j < arity K) (r) (hr : r ≤ last K) : a j r ≤ K := by
    rcases hr.eq_or_lt with e | e
    · subst r
      exact (h.root.gap j (by unfold arity at hj; split at hj <;> omega)).2.1
    · exact ((h.arm j hj).next r e).1
  have hz := (h.root.gap 0 (by omega)).1
  refine ⟨⟨fun j hj => (h.root.gap j hj).reflect, fun i hi j hj e => h.root.inj i hi j hj ?_⟩,
    fun j hj => ?_⟩
  · have := (h.root.gap i hi).2.1
    have := (h.root.gap j hj).2.1
    omega
  have g := h.arm j hj
  have ep : pin K (!p j) = K - pin K (p j) := by cases p j <;> simp [pin]; omega
  have eh : high K (!p j) = K - high K (p j) := by cases p j <;> simp [high]
  have hp := g.start.1
  refine ⟨ep.symm ▸ g.start.reflect, ?_, fun r hr => (g.next r hr).reflect, ?_, ?_, ?_, ?_⟩
  · rw [eh]
    have := g.source
    have := g.start.2.1
    have : high K (p j) ≤ K := by unfold high; split <;> omega
    omega
  · intro r hr
    have := hb j hj r (by omega)
    have := hb j hj (r + 2) (by omega)
    have := g.skip r hr
    omega
  · intro hr
    rw [ep]
    have := g.first hr
    have := hb j hj 1 hr
    omega
  · intro hr
    rw [ep]
    have := g.short hr
    omega
  · intro r hr
    have := g.long r hr
    have := hb j hj r (by omega)
    omega

-- The final label on a seven-edge arm is 3 for a low pin, and 2 or 4 for a high pin.
private theorem arm_four {b : Bool} (g : Arm 4 b 0 f) (e : Gap 4 0 (f 5)) :
    (f 5 = 3 ↔ b = false) := by
  have h := g.start
  have s := g.source
  have n := g.first (by decide)
  have l := g.long 4 (by decide)
  have h0 := g.next 0 (by decide)
  have h1 := g.next 1 (by decide)
  have h2 := g.next 2 (by decide)
  have h3 := g.next 3 (by decide)
  have h4 := g.next 4 (by decide)
  have s0 := g.skip 0 (by decide)
  have s1 := g.skip 1 (by decide)
  have s2 := g.skip 2 (by decide)
  have s3 := g.skip 3 (by decide)
  cases b <;> norm_num [Gap, high, pin] at * <;> omega

-- For K ≥ 5 the leaf must take K: a pin of K - 1 forbids K by adjacency, and a pin of 1
-- has a hub labeled K two steps from the arm's end. Thus 2 and K - 1 occur on actual arms,
-- and they require opposite signals.
private theorem Fan.mixed_zero (h : Fan K p 0 a) (hk : 4 ≤ K)
    (rep : ∀ j, 3 ≤ j → p j = p 0) : Mixed p := by
  rintro ⟨h1, h2⟩
  have eq (j : ℕ) : p j = p 0 := by
    rcases j with _ | _ | _ | j
    · rfl
    · exact h1.symm
    · exact h2.symm
    · exact rep _ (by omega)
  have hit (v : ℕ) (hv : 2 ≤ v) (hv' : v ≤ K) :=
    h.root.hit hk v (by unfold Gap; omega)
  obtain ⟨i, hi, ei⟩ := hit 2 (by omega) (by omega)
  by_cases e : K = 4
  · subst K
    obtain ⟨j, hj, ej⟩ := hit 3 (by omega) (by omega)
    have a1 := arm_four (h.arm i hi) (h.root.gap i hi)
    have a2 := arm_four (h.arm j hj) (h.root.gap j hj)
    rw [eq i] at a1
    rw [eq j] at a2
    change a i 5 = 2 at ei
    exact absurd (a1.mpr (a2.mp ej)) (by omega)
  obtain ⟨j, hj, ej⟩ := hit (K - 1) (by omega) (by omega)
  obtain ⟨k, hh, ek⟩ := hit K (by omega) (by omega)
  have bound (r) (hr : r < K - 2) := h.arm r (by simp [arity, e, hr])
  simp only [last, e, ↓reduceIte] at ei ej ek
  have hkl : ¬ k < K - 2 := by
    intro hl
    have g := (bound k hl).start
    have u := (bound k hl).source
    cases hp : p k <;> simp [hp, pin, high, Gap] at g u <;> omega
  have ni : i ≠ k := by rintro rfl; omega
  have nj : j ≠ k := by rintro rfl; omega
  have gi := (bound i (by omega)).start
  have gj := (bound j (by omega)).start
  rw [eq i] at gi
  rw [eq j] at gj
  cases hp : p 0 <;> simp [hp, pin, Gap] at gi gj <;> omega

private theorem Fan.mixed (h : Fan K p z a) (hk : 4 ≤ K)
    (rep : ∀ j, 3 ≤ j → p j = p 0) : Mixed p := by
  rcases h.root.extreme hk with rfl | rfl
  · exact h.mixed_zero hk rep
  · have g := h.reflect hk
    rw [Nat.sub_self] at g
    simpa [Mixed] using g.mixed_zero hk (fun j hj => by rw [rep j hj])

-- In the standard order the first signal is the minority. All additional arms can
-- use their own indices, since 3 through K - 3 work for both pin labels.
private def smallPath : ℕ → ℕ → ℕ
  | 0 => fun | 0 => 3 | 1 => 0 | 2 => 2 | 3 => 4 | 4 => 1 | _ => 3
  | 1 => fun | 0 => 1 | 1 => 4 | 2 => 2 | 3 => 0 | 4 => 4 | _ => 2
  | _ => fun | 0 => 1 | 1 => 4 | 2 => 0 | 3 => 3 | 4 => 1 | _ => 4

private def regular (K j : ℕ) : ℕ :=
  if j = 0 then 2 else if j = 1 then K - 2 else if j = 2 then K - 1
  else if j = K - 2 then K else j

private def paths (K j : ℕ) : ℕ → ℕ :=
  if K = 4 then smallPath j else fun _ => regular K j

private theorem paths_star (hk : 4 ≤ K) : Star K 0 (fun j => paths K j (last K)) := by
  by_cases e : K = 4
  · subst K
    constructor
    · intro i hi
      change i < 3 at hi
      interval_cases i <;> unfold Gap <;> decide
    · intro i hi j hj
      change i < 3 at hi
      change j < 3 at hj
      interval_cases i <;> interval_cases j <;> decide
  constructor
  · intro i hi
    simp only [Gap, paths, e, ↓reduceIte, regular]
    split_ifs <;> omega
  · intro i hi j hj
    simp only [paths, e, ↓reduceIte, regular]
    split_ifs <;> omega

private theorem paths_arm (hk : 4 ≤ K) (j : ℕ) (hj : j < arity K) (b : Bool)
    (h : j < 3 → b = if j = 0 then decide (K ≠ 4) else decide (K = 4)) :
    Arm K b 0 (paths K j) := by
  by_cases e : K = 4
  · subst K
    change j < 3 at hj
    rw [h hj]
    interval_cases j <;> constructor <;> try (first | decide | unfold Gap; decide)
    all_goals
      intro r hr
      simp only [last, ↓reduceIte] at hr
      have : r ≤ 4 := by omega
      interval_cases r <;> first | omega | decide
  simp [arity, e] at hj
  have hs : Gap K (pin K b) (regular K j) ∧ high K b ≠ regular K j := by
    by_cases hl : j < 3
    · rw [h hl]
      interval_cases j <;> simp [e, Gap, pin, high, regular] <;> omega
    · have he : regular K j = j := by unfold regular; split_ifs <;> omega
      rw [he]
      cases b <;> simp [Gap, high, pin] <;> omega
  constructor <;> simp [last, paths, e, hs.1, hs.2]
  cases b <;> simp [pin]; omega

private theorem minority (b c d : Bool) (h : ¬(b = c ∧ b = d)) :
    ∃ i < 3, ∀ j < 3, (if j = 0 then b else if j = 1 then c else d) =
      if j = i then (if i = 0 then b else if i = 1 then c else d)
      else !(if i = 0 then b else if i = 1 then c else d) := by
  cases b <;> cases c <;> cases d <;> simp at h
  all_goals
    first | refine ⟨0, by decide, ?_⟩; intro j hj; interval_cases j <;> decide
          | refine ⟨1, by decide, ?_⟩; intro j hj; interval_cases j <;> decide
          | refine ⟨2, by decide, ?_⟩; intro j hj; interval_cases j <;> decide

private theorem fan_exists (hk : 4 ≤ K) (hm : Mixed p) : ∃ z a, Fan K p z a := by
  obtain ⟨i, hi, he⟩ := minority (p 0) (p 1) (p 2) hm
  have hh (j : ℕ) (hj : j < 3) : (if j = 0 then p 0 else if j = 1 then p 1 else p 2) = p j := by
    interval_cases j <;> rfl
  let s := Equiv.swap i 0
  have hs (j n : ℕ) (hn : 3 ≤ n) (hj : j < n) : s j < n := by
    simp only [s, Equiv.swap_apply_def]
    split_ifs <;> omega
  have ha : 3 ≤ arity K := by unfold arity; split <;> omega
  let q := fun j => if p i = decide (K ≠ 4) then p j else !p j
  have hf : Fan K q 0 (fun j => paths K (s j)) := by
    have t := paths_star hk
    refine ⟨⟨fun j hj => t.gap _ (hs j _ (by omega) hj), fun j hj k hk' e =>
      s.injective (t.inj _ (hs j _ (by omega) hj) _ (hs k _ (by omega) hk') e)⟩,
      fun j hj => paths_arm hk _ (hs j _ ha hj) _ ?_⟩
    intro hl
    have hj : j < 3 := by simpa [s] using hs (s j) 3 le_rfl hl
    have eq := he j hj
    rw [hh j hj, hh i hi] at eq
    have ez : s j = 0 ↔ j = i := by simpa [s] using (s.injective.eq_iff (a := j) (b := i))
    simp only [q, eq, ez]
    cases hpi : p i <;> by_cases h4 : K = 4 <;> by_cases hji : j = i <;> simp [h4, hji]
  by_cases e : p i = decide (K ≠ 4)
  · simp only [q, e, ↓reduceIte] at hf
    exact ⟨_, _, hf⟩
  · have hr := hf.reflect hk
    simp only [q, e, ↓reduceIte, Bool.not_not] at hr
    exact ⟨_, _, hr⟩

/-! ### The graph on named vertices -/

private abbrev Lit := ℕ × Bool
private abbrev Triple := Lit × Lit × Lit

private def pick (c : Triple) (j : ℕ) : Lit :=
  if j = 1 then c.2.1 else if j = 2 then c.2.2 else c.1

private def signal (σ : ℕ → Bool) (c : Triple) (j : ℕ) : Bool :=
  σ (pick c j).1 == (pick c j).2

private def Realizable (cs : List Triple) : Prop := ∃ σ, ∀ c ∈ cs, Mixed (signal σ c)

private def vars (cs : List Triple) := cs.flatMap fun c => [c.1.1, c.2.1.1, c.2.2.1]
private def count (K : ℕ) (cs : List Triple) := arity K * cs.length + 1
private def slot (K i j : ℕ) := arity K * i + j + 1
private def input (cs : List Triple) (i j : ℕ) := pick (cs.getD i default) j

private theorem slot_lt {i j k : ℕ} (hj : j < arity K) (hi : i < k) :
    slot K i j ≤ arity K * k := by
  have := Nat.mul_le_mul_left (arity K) hi
  rw [Nat.mul_succ] at this
  unfold slot
  omega

private theorem slot_inj {i j i' j' : ℕ} (hj : j < arity K) (hj' : j' < arity K)
    (h : slot K i j = slot K i' j') : i = i' ∧ j = j' := by
  rcases lt_trichotomy i i' with hl | rfl | hl
  · have := slot_lt hj hl
    unfold slot at *
    omega
  · unfold slot at h
    omega
  · have := slot_lt hj' hl
    unfold slot at *
    omega

-- Only variables in the formula get chains. The unused slots at the two ends
-- ensure that every output in use has saturated stars on both sides.
private inductive V where
  | hub (x t : ℕ) (b : Bool)
  | port (x t : ℕ) (b : Bool)
  | beam (x t r : ℕ)
  | step (i j r : ℕ)
  | root (i : ℕ)

open V

private inductive Arc (K : ℕ) (cs : List Triple) : V → V → Prop where
  | link {x t} (hx : x ∈ vars cs) (ht : t ≤ count K cs) :
      Arc K cs (hub x t true) (hub x (t + 1) false)
  | output {x t b} (hx : x ∈ vars cs) (ht : t ≤ count K cs) :
      Arc K cs (hub x t b) (port x t b)
  | joint {x t b r} (hx : x ∈ vars cs) (ht : t ≤ count K cs) (hr : r < K - 3) :
      Arc K cs (hub x t b) (beam x t r)
  | lead {i j x t b} (hi : i < cs.length) (hj : j < arity K) (he : (x, b) = input cs i j)
      (ht : t = slot K i j) : Arc K cs (port x t b) (step i j 0)
  | path {i j r} (hi : i < cs.length) (hj : j < arity K) (hr : r < last K) :
      Arc K cs (step i j r) (step i j (r + 1))
  | finish {i j r} (hi : i < cs.length) (hj : j < K - 1) (hr : r = last K) :
      Arc K cs (step i j r) (root i)

private structure Good (K : ℕ) (cs : List Triple) (g : V → ℕ) : Prop where
  gap : ∀ {u v}, Arc K cs u v → Gap K (g u) (g v)
  out : ∀ {u v w}, Arc K cs w u → Arc K cs w v → g u = g v → u = v
  into : ∀ {u v w}, Arc K cs u w → Arc K cs v w → g u = g v → u = v
  across : ∀ {u v w}, Arc K cs u w → Arc K cs w v → g u ≠ g v

variable {cs : List Triple} {g : V → ℕ}

private def paint (K : ℕ) (σ : ℕ → Bool) (z : ℕ → ℕ) (a : ℕ → ℕ → ℕ → ℕ) : V → ℕ
  | hub x _ b => high K (σ x == b)
  | port x _ b => pin K (σ x == b)
  | beam _ _ r => r + 2
  | step i j r => a i j r
  | root i => z i

private theorem paint_good (hk : 4 ≤ K) (σ : ℕ → Bool) (Z : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℕ)
    (hf : ∀ i < cs.length, Fan K (signal σ (cs.getD i default)) (Z i) (A i)) :
    Good K cs (paint K σ Z A) := by
  have ha (i j x b) (hi : i < cs.length) (hj : j < arity K) (he : (x, b) = input cs i j) :
      Arm K (σ x == b) (Z i) (A i j) := by
    have h := (hf i hi).arm j hj
    unfold signal at h
    unfold input at he
    rw [← he] at h
    exact h
  constructor
  · intro u v e
    cases e with
    | link => simp [paint, high, Gap]; split_ifs <;> simp_all <;> omega
    | output => simp only [paint, high, pin, Gap]; split <;> omega
    | joint => simp only [paint, high, Gap]; split <;> omega
    | lead hi hj he => exact (ha _ _ _ _ hi hj he).start
    | path hi hj hr => exact ((hf _ hi).arm _ hj).next _ hr
    | finish hi hj hr => subst_vars; exact ((hf _ hi).root.gap _ hj).symm
  · intro u v w e d h
    cases e <;> cases d <;> try rfl
    case lead.lead =>
      rename_i hj _ ht _ _ _ hj' ht' _
      obtain ⟨rfl, rfl⟩ := slot_inj hj hj' (ht.symm.trans ht')
      rfl
    case joint.joint => simpa [paint] using h
    case path.finish => omega
    case finish.path => omega
    all_goals simp only [paint, high, pin] at h; split_ifs at h <;> omega
  · intro u v w e d h
    cases e <;> cases d <;> try rfl
    case joint.joint =>
      rename_i x _ b _ _ _ _ b' _ _ _
      cases b <;> cases b' <;> cases hσ : σ x <;> simp [paint, high, hσ] at h ⊢ <;> omega
    case lead.lead => grind
    case finish.finish =>
      rename_i hi hj _ _ _ hj' _ _
      subst_vars
      rw [(hf _ hi).root.inj _ hj _ hj' h]
  · intro u v w e d
    cases e <;> cases d
    case link.output => simp [paint, high, pin]; split_ifs <;> simp_all; omega
    case link.joint => simp only [paint, high]; split <;> omega
    case output.lead hi hj _ he => exact (ha _ _ _ _ hi hj he).source
    case lead.path hi hj he _ _ _ hr => exact (ha _ _ _ _ hi hj he).first hr
    case lead.finish hi hj he _ _ _ hr => exact (ha _ _ _ _ hi hj he).short hr.symm
    case path.path hi hj _ _ _ hr => exact ((hf _ hi).arm _ hj).skip _ hr
    case path.finish hi hj _ _ _ hr => exact ((hf _ hi).arm _ hj).long _ hr

private theorem good_of_realizable (hk : 4 ≤ K) (h : Realizable cs) : ∃ g, Good K cs g := by
  classical
  obtain ⟨σ, hs⟩ := h
  have hfan (i : ℕ) : ∃ z a, i < cs.length → Fan K (signal σ (cs.getD i default)) z a := by
    by_cases hi : i < cs.length
    · obtain ⟨z, a, ha⟩ := fan_exists hk (hs (cs.getD i default)
        (by rw [List.getD_eq_getElem cs default hi]; exact List.getElem_mem _))
      exact ⟨z, a, fun _ => ha⟩
    · exact ⟨0, fun _ _ => 0, fun hi' => (hi hi').elim⟩
  choose Z A ha using hfan
  exact ⟨_, paint_good hk σ Z A ha⟩

private def Touch (K : ℕ) (cs : List Triple) (u v : V) := Arc K cs u v ∨ Arc K cs v u

private theorem Good.sep (h : Good K cs g) {u v w : V}
    (e : Touch K cs w u) (d : Touch K cs w v) (eq : g u = g v) : u = v := by
  rcases e with e | e <;> rcases d with d | d
  · exact h.out e d eq
  · exact (h.across d e eq.symm).elim
  · exact (h.across e d eq).elim
  · exact h.into e d eq

private theorem Good.star (h : Good K cs g) {w : V} (nb : ℕ → V)
    (he : ∀ i < K - 1, Touch K cs w (nb i)) (hi : Function.Injective nb) :
    Star K (g w) (fun i => g (nb i)) := by
  refine ⟨fun i h₁ => ?_, fun i h₁ j h₂ eq => hi (h.sep (he i h₁) (he j h₂) eq)⟩
  exact (he i h₁).elim (fun e => h.gap e) fun e => (h.gap e).symm

private def partner (x t : ℕ) (b : Bool) : V :=
  if b then hub x (t + 1) false else hub x (t - 1) true

private def neighbors (x t : ℕ) (b : Bool) : ℕ → V
  | 0 => partner x t b
  | 1 => port x t b
  | r + 2 => beam x t r

private theorem Good.hub_star (h : Good K cs g) {x t : ℕ} (hx : x ∈ vars cs)
    (ht : t ≤ count K cs) {b : Bool} (hb : b = true ∨ 0 < t) :
    Star K (g (hub x t b)) (fun i => g (neighbors x t b i)) := by
  apply h.star
  · rintro (_ | _ | r) hr
    · cases b
      · have he : t - 1 + 1 = t := by simp at hb; omega
        right
        simpa [neighbors, partner, he] using
          (Arc.link hx (show t - 1 ≤ count K cs by omega))
      · exact Or.inl (.link hx ht)
    · exact Or.inl (.output hx ht)
    · exact Or.inl (.joint hx ht (by omega))
  · rintro (_ | _ | r) (_ | _ | s) <;> cases b <;> simp [neighbors, partner]

private def readBit (g : V → ℕ) (x : ℕ) : Bool := decide (g (hub x 0 true) = 0)

-- The two hubs in a slot see each other through a common neighbor, and consecutive
-- slots are joined directly. Both kinds of connection force opposite extremes.
private theorem Good.hub_value (h : Good K cs g) (hk : 4 ≤ K) {x t : ℕ} (hx : x ∈ vars cs)
    (ht : t ≤ count K cs) (b : Bool) (hb : b = true ∨ 0 < t) :
    g (hub x t b) = high K (readBit g x == b) := by
  induction t generalizing b with
  | zero =>
    have hz := (h.hub_star hx ht (b := true) (Or.inl rfl)).extreme hk
    simp at hb
    subst b
    simp [high, readBit]
    split <;> omega
  | succ t ih =>
    have pre := ih (by omega) true (Or.inl rfl)
    have el := (h.gap (.link (t := t) hx (by omega))).2.2
    have hf := (h.hub_star hx ht (b := false) (Or.inr (by omega))).extreme hk
    have ht' := (h.hub_star hx ht (b := true) (Or.inl rfl)).extreme hk
    have en : g (hub x (t + 1) true) ≠ g (hub x (t + 1) false) := by
      intro e
      cases h.into (.joint (r := 0) hx ht (by omega)) (.joint hx ht (by omega)) e
    cases b <;> cases e : readBit g x <;> simp [e, high] at pre ⊢ <;> omega

-- At an interior hub the direct neighbor uses the opposite extreme. The K - 3 shared
-- neighbors can use only 2 through K - 2, leaving exactly one label for the port.
private theorem Good.port_value (h : Good K cs g) (hk : 4 ≤ K) {x t : ℕ} (hx : x ∈ vars cs)
    (ht : 0 < t) (hu : t < count K cs) (b : Bool) :
    g (port x t b) = pin K (readBit g x == b) := by
  have h0 := h.hub_value hk hx hu.le b (.inr ht)
  have h1 := h.hub_value hk hx hu.le (!b) (.inr ht)
  have hp : g (partner x t b) = high K (readBit g x == !b) := by
    cases b
    · exact h.hub_value hk hx (show t - 1 ≤ count K cs by omega) true (.inl rfl)
    · exact h.hub_value hk hx hu false (.inr (by omega))
  have hgap : Gap K (g (hub x t b)) (pin K (readBit g x == b)) := by
    rw [h0]
    cases (readBit g x == b) <;> simp [Gap, high, pin] <;> omega
  obtain ⟨i, hi, he⟩ := (h.hub_star hx hu.le (b := b) (.inr ht)).hit hk _ hgap
  rcases i with _ | _ | r
  · change g (partner x t b) = _ at he
    rw [hp] at he
    cases b <;> cases e : readBit g x <;> simp [e, high, pin] at he <;> omega
  · exact he
  · change g (beam x t r) = _ at he
    have e := (h.gap (.joint (b := !b) (r := r) hx hu.le (by omega))).2.2
    rw [he, h1] at e
    cases b <;> cases eb : readBit g x <;> simp [eb, high, pin] at e <;> omega

private theorem realizable_of_good (hk : 4 ≤ K) (h : Good K cs g) : Realizable cs := by
  refine ⟨readBit g, fun c hc => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  rw [← List.getD_eq_getElem cs default hi]
  apply Fan.mixed (z := g (root i)) (a := fun j r => g (step i j r)) _ hk
  · intro j hj
    simp [signal, pick, show j ≠ 1 by omega, show j ≠ 2 by omega]
  constructor
  · exact h.star (fun j => step i j (last K)) (fun j hj => .inr (.finish hi hj rfl))
      (by intro j k he; simpa using he)
  intro j hj
  let l := input cs i j
  have hx : l.1 ∈ vars cs := by
    refine List.mem_flatMap.mpr ⟨cs.getD i default, ?_, ?_⟩
    · rwa [List.getD_eq_getElem cs default hi]
    simp only [l, input, pick]
    split_ifs <;> simp
  have ht : slot K i j < count K cs := Nat.lt_succ_of_le (slot_lt hj hi)
  have hp : 0 < slot K i j := Nat.succ_pos _
  have dl : Arc K cs (port l.1 (slot K i j) l.2) (step i j 0) := .lead hi hj rfl rfl
  have db : Arc K cs (hub l.1 (slot K i j) l.2) (port l.1 (slot K i j) l.2) := .output hx ht.le
  have de : Arc K cs (step i j (last K)) (root i) :=
    .finish hi (by unfold arity at hj; split at hj <;> omega) rfl
  have hv := h.port_value hk hx hp ht l.2
  have hu := h.hub_value hk hx ht.le l.2 (.inr hp)
  change Arm K (readBit g l.1 == l.2) _ _
  refine ⟨hv ▸ h.gap dl, hu ▸ h.across db dl, fun r hr => h.gap (.path hi hj hr),
    fun r hr => h.across (.path hi hj (by omega)) (.path hi hj hr), ?_, ?_, ?_⟩
  · intro hr
    rw [← hv]
    exact h.across dl (.path hi hj hr)
  · intro hr
    rw [← hv]
    rw [hr] at de
    exact h.across dl de
  · intro r hr
    rw [← hr] at de
    exact h.across (.path hi hj (by omega)) de

/-! ### Emitting a simple edge list -/

private def edges (K : ℕ) (cs : List Triple) : List (V × V) :=
  ((vars cs).flatMap fun x => (List.range (count K cs + 1)).flatMap fun t =>
    (hub x t true, hub x (t + 1) false) ::
      [true, false].flatMap fun b => (hub x t b, port x t b) ::
        (List.range (K - 3)).map fun r => (hub x t b, beam x t r)) ++
  (List.range cs.length).flatMap fun i =>
    ((List.range (arity K)).flatMap fun j =>
      (port (input cs i j).1 (slot K i j) (input cs i j).2, step i j 0) ::
        (List.range (last K)).map fun r => (step i j r, step i j (r + 1))) ++
    (List.range (K - 1)).map fun j => (step i j (last K), root i)

private theorem mem_edges {u v : V} : (u, v) ∈ edges K cs ↔ Arc K cs u v := by
  simp only [edges, List.mem_append, List.mem_flatMap, List.mem_range, Nat.lt_succ_iff,
    List.mem_cons, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro (⟨x, hx, t, ht, (⟨rfl, rfl⟩ | ⟨b, _, (⟨rfl, rfl⟩ | ⟨r, hr, e⟩)⟩)⟩ |
      ⟨i, hi, (⟨j, hj, (⟨rfl, rfl⟩ | ⟨r, hr, e⟩)⟩ | ⟨j, hj, e⟩)⟩)
    · exact .link hx ht
    · exact .output hx ht
    · obtain ⟨rfl, rfl⟩ := e
      exact .joint hx ht hr
    · exact .lead hi hj rfl rfl
    · obtain ⟨rfl, rfl⟩ := e
      exact .path hi hj hr
    · obtain ⟨rfl, rfl⟩ := e
      exact .finish hi hj rfl
  · intro h
    cases h with
    | link hx ht => exact .inl ⟨_, hx, _, ht, .inl ⟨rfl, rfl⟩⟩
    | @output x t b hx ht =>
      exact .inl ⟨_, hx, _, ht, .inr ⟨b, by simp, .inl ⟨rfl, rfl⟩⟩⟩
    | @joint x t b r hx ht hr =>
      exact .inl ⟨_, hx, _, ht, .inr ⟨b, by simp, .inr ⟨_, hr, rfl, rfl⟩⟩⟩
    | lead hi hj he ht =>
      rw [ht]
      refine .inr ⟨_, hi, .inl ⟨_, hj, .inl ⟨?_, rfl⟩⟩⟩
      rw [← he]
    | path hi hj hr => exact .inr ⟨_, hi, .inl ⟨_, hj, .inr ⟨_, hr, rfl, rfl⟩⟩⟩
    | finish hi hj hr => subst_vars; exact .inr ⟨_, hi, .inr ⟨_, hj, rfl, rfl⟩⟩

private def code : V → ℕ
  | hub x t b => Nat.pair 0 (Nat.pair x (Nat.pair t b.toNat))
  | port x t b => Nat.pair 1 (Nat.pair x (Nat.pair t b.toNat))
  | beam x t r => Nat.pair 2 (Nat.pair x (Nat.pair t r))
  | step i j r => Nat.pair 3 (Nat.pair i (Nat.pair j r))
  | root i => Nat.pair 4 i

private theorem code_injective : Function.Injective code := by
  have hb (b c : Bool) : b.toNat = c.toNat ↔ b = c := by cases b <;> cases c <;> decide
  rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) <;> simp [code, Nat.pair_eq_pair, hb]

private abbrev Edge := ℕ × ℕ
private def emit (K : ℕ) (cs : List Triple) :=
  (edges K cs).map fun e => (code e.1, code e.2)

-- A variable may occur more than once. Keep only one copy of each emitted arc.
private def insertEdge (es : List Edge) (e : Edge) := if es.contains e then es else e :: es

private theorem insert_spec (es l : List Edge) (hl : l.Nodup) :
    (es.foldl insertEdge l).Nodup ∧ ∀ e, e ∈ es.foldl insertEdge l ↔ e ∈ l ∨ e ∈ es := by
  induction es generalizing l with
  | nil => simp [hl]
  | cons e es ih =>
    rw [List.foldl_cons, insertEdge]
    split
    · rename_i h
      simp only [List.contains_iff_mem] at h
      exact ⟨(ih l hl).1, fun d => by rw [(ih l hl).2, List.mem_cons]; grind⟩
    · rename_i h
      have hn : (e :: l).Nodup := by simpa [hl] using h
      exact ⟨(ih _ hn).1, fun d => by rw [(ih _ hn).2]; simp only [List.mem_cons]; tauto⟩

private def ends (es : List Edge) := es.flatMap fun e => [e.1, e.2]

private def pack (es : List Edge) : L21LabelingFixedSpanInstance :=
  ((ends es).foldl max 0 + 1, es.foldl insertEdge [])

private def target (K : ℕ) (cs : List Triple) := pack (emit K cs)

private theorem fold_max (xs : List ℕ) (m : ℕ) :
    m ≤ xs.foldl max m ∧ ∀ n ∈ xs, n ≤ xs.foldl max m := by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h, h'⟩ := ih (max m x)
    simp only [List.foldl_cons, List.forall_mem_cons]
    exact ⟨le_trans (le_max_left _ _) h, le_trans (le_max_right _ _) h, h'⟩

private theorem target_edges {i j : ℕ} : (i, j) ∈ (target K cs).2 ↔
    ∃ u v, Arc K cs u v ∧ code u = i ∧ code v = j := by
  simp only [target, pack, (insert_spec _ [] (by simp)).2, List.not_mem_nil, false_or,
    emit, List.mem_map, Prod.exists, mem_edges, Prod.mk.injEq]

private theorem formed (K : ℕ) (cs : List Triple) : WellFormed (target K cs) := by
  refine ⟨(insert_spec _ [] (by simp)).1, ?_⟩
  rintro ⟨i, j⟩ he
  have hm : (i, j) ∈ emit K cs := by
    simpa using ((insert_spec (emit K cs) [] (by simp)).2 _).mp he
  have lb := (fold_max (ends (emit K cs)) 0).2
  refine ⟨Nat.lt_succ_of_le (lb i (List.mem_flatMap.mpr ⟨_, hm, by simp⟩)),
    Nat.lt_succ_of_le (lb j (List.mem_flatMap.mpr ⟨_, hm, by simp⟩)), ?_, ?_⟩
  · obtain ⟨u, v, e, rfl, rfl⟩ := target_edges.mp he
    intro eq
    have := code_injective eq
    cases e <;> simp_all only [V.step.injEq, Nat.left_eq_add, and_self, and_false, reduceCtorEq,
      V.hub.injEq, Bool.true_eq_false, one_ne_zero]
  · obtain ⟨u, v, e, rfl, rfl⟩ := target_edges.mp he
    intro rev
    obtain ⟨w, y, d, hw, hy⟩ := target_edges.mp rev
    obtain rfl := code_injective hw
    obtain rfl := code_injective hy
    cases e <;> cases d

private theorem graph_adj {i j : Fin (target K cs).1} :
    (Graph (target K cs)).Adj i j ↔ ∃ u v, Touch K cs u v ∧ code u = i.val ∧ code v = j.val := by
  have hn {x y : ℕ} (h : (x, y) ∈ (target K cs).2) : x ≠ y := ((formed K cs).2 _ h).2.2.1
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · obtain ⟨u, v, e, hu, hv⟩ := target_edges.mp h
      exact ⟨u, v, .inl e, hu, hv⟩
    · obtain ⟨u, v, e, hu, hv⟩ := target_edges.mp h
      exact ⟨v, u, .inr e, hv, hu⟩
  · rintro ⟨u, v, e | e, hu, hv⟩
    · have h := target_edges.mpr ⟨_, _, e, hu, hv⟩
      exact ⟨fun eq => hn h (congrArg Fin.val eq), .inl h⟩
    · have h := target_edges.mpr ⟨_, _, e, hv, hu⟩
      exact ⟨fun eq => hn h (congrArg Fin.val eq.symm), .inr h⟩

private theorem Touch.gap {u v : V} (e : Touch K cs u v) (h : Good K cs g) :
    Gap K (g u) (g v) := e.elim (fun d => h.gap d) fun d => (h.gap d).symm

private theorem feasible_of_good (h : Good K cs g) :
    L21LabelingFixedSpanFeasible K (target K cs) := by
  let : Nonempty V := ⟨root 0⟩
  let F : Fin (target K cs).1 → Fin (K + 1) := fun i =>
    ⟨min K (g (Function.invFun code i.val)), Nat.lt_succ_of_le (min_le_left _ _)⟩
  have eq {u : V} {i : Fin (target K cs).1} (hu : code u = i.val) (hl : g u ≤ K) :
      (F i).val = g u := by
    change min K (g (Function.invFun code i.val)) = _
    rw [← hu, Function.leftInverse_invFun code_injective, min_eq_right hl]
  refine ⟨F, ?_, ?_⟩
  · intro i j e
    obtain ⟨u, v, d, hu, hv⟩ := graph_adj.mp e
    obtain ⟨h₁, h₂, he⟩ := d.gap h
    rw [eq hu h₁, eq hv h₂]
    exact he
  · intro i j k hij ei ej e
    obtain ⟨w, u, d, hw, hu⟩ := graph_adj.mp ei.symm
    obtain ⟨w', v, d', hw', hv⟩ := graph_adj.mp ej
    obtain rfl := code_injective (hw.trans hw'.symm)
    have he := congrArg Fin.val e
    rw [eq hu (d.gap h).2.1, eq hv (d'.gap h).2.1] at he
    obtain rfl := h.sep d d' he
    exact hij (Fin.ext (hu.symm.trans hv))

private theorem good_of_feasible (h : L21LabelingFixedSpanFeasible K (target K cs)) :
    ∃ g, Good K cs g := by
  obtain ⟨F, hg, hd⟩ := h
  have hp : 0 < (target K cs).1 := Nat.succ_pos _
  let v : V → Fin (target K cs).1 := fun u => ⟨code u % _, Nat.mod_lt _ hp⟩
  have ev {u w : V} (e : Touch K cs u w) : (v u).val = code u := by
    apply Nat.mod_eq_of_lt
    rcases e with e | e
    · exact ((formed K cs).2 _ (target_edges.mpr ⟨_, _, e, rfl, rfl⟩)).1
    · exact ((formed K cs).2 _ (target_edges.mpr ⟨_, _, e, rfl, rfl⟩)).2.1
  have ea {u w : V} (e : Touch K cs u w) : (Graph (target K cs)).Adj (v u) (v w) :=
    graph_adj.mpr ⟨_, _, e, (ev e).symm, (ev (Or.symm e)).symm⟩
  have sep {u w y : V} (e : Touch K cs u w) (d : Touch K cs y w)
      (eq : (F (v u)).val = (F (v y)).val) : u = y := by
    have he : v u = v y := by
      by_contra hn
      exact hd _ _ _ hn (ea e) (ea d).symm (Fin.ext eq)
    exact code_injective ((ev e).symm.trans ((congrArg Fin.val he).trans (ev d)))
  refine ⟨fun u => (F (v u)).val, fun {u w} e => ⟨Nat.le_of_lt_succ (F (v u)).isLt,
    Nat.le_of_lt_succ (F (v w)).isLt, hg _ _ (ea (.inl e))⟩,
    fun e d => sep (.inr e) (.inr d), fun e d => sep (.inl e) (.inl d), ?_⟩
  intro u y w e d he
  obtain rfl := sep (.inl e) (.inr d) he
  cases e <;> cases d

/-! ### Splitting monotone clauses -/

open MonotoneThreeSat (MonotoneThreeSatInstance MonotoneThreeSatFeasible monotoneThreeSatDec)

private def orig (l : Lit) : Lit := (Nat.pair 0 l.1, l.2)

-- Tag 0 keeps the original variables, tag 1 supplies one auxiliary t per clause, and
-- tag 2 gives the common reference d. Impose NAE(a,b,t) and NAE(¬t,c,d). In decoding,
-- complement the whole assignment if d is true.
private def triples (φ : CNF) : List Triple :=
  (List.range φ.length).flatMap fun i =>
    let c := φ.getD i []
    [(orig (c.getD 0 default), orig (c.getD 1 default), Nat.pair 1 i, true),
      ((Nat.pair 1 i, false), orig (c.getD 2 default), Nat.pair 2 0, true)]

private def Both (a b c t d : Bool) : Prop :=
  ¬(a = b ∧ a = t) ∧ ¬((!t) = c ∧ (!t) = d)

private def value (σ : ℕ → Bool) (l : Lit) : Bool := σ (Nat.pair 0 l.1) == l.2

private theorem triples_spec (φ : CNF) (σ : ℕ → Bool) :
    (∀ c ∈ triples φ, Mixed (signal σ c)) ↔ ∀ i < φ.length,
      let c := φ.getD i []
      Both (value σ (c.getD 0 default)) (value σ (c.getD 1 default)) (value σ (c.getD 2 default))
        (σ (Nat.pair 1 i)) (σ (Nat.pair 2 0)) := by
  simp only [triples, List.forall_mem_flatMap, List.mem_range, List.forall_mem_cons]
  simp [Mixed, signal, pick, orig, value, Both]

private def extend (φ : CNF) (v : ℕ → Bool) (x : ℕ) : Bool :=
  let y := Nat.unpair x
  let c := φ.getD y.2 []
  let test := fun l : Lit => v l.1 == l.2
  if y.1 = 0 then v y.2 else if y.1 = 1 then
    !(test (c.getD 0 default) || test (c.getD 1 default)) else false

private theorem split_correct (i : MonotoneThreeSatInstance) (hw : MonotoneThreeSat.WellFormed i) :
    MonotoneThreeSatFeasible i ↔ Realizable (triples i.2) := by
  constructor
  · rintro ⟨l, _, hl⟩
    let v := fun x => l.getD x false
    refine ⟨extend i.2 v, (triples_spec _ _).mpr ?_⟩
    intro j hj
    have hm : i.2.getD j [] ∈ i.2 := by
      rw [List.getD_eq_getElem i.2 [] hj]
      exact List.getElem_mem _
    obtain ⟨a, b, c, e⟩ := List.length_eq_three.mp (hw _ hm).1
    have ht : CNFClause.Satisfies v [a, b, c] := e ▸ hl _ hm
    have hb : ∀ x y z : Bool, (x = true ∨ y = true ∨ z = true) → Both x y z (!(x || y)) false := by
      unfold Both
      decide
    simp only [value, extend, Nat.unpair_pair, e, ↓reduceIte, one_ne_zero,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, List.getD_cons_zero, List.getD_cons_succ]
    apply hb
    simpa [CNFClause.satisfies_cons] using ht
  · rintro ⟨σ, hs⟩
    let v := fun x => σ (Nat.pair 0 x) ^^ σ (Nat.pair 2 0)
    let l := List.ofFn fun x : Fin i.1 => v x.val
    have hv (x : ℕ) (hx : x < i.1) : l.getD x false = v x := by
      simp [l, List.getD_eq_getElem?_getD, hx]
    refine ⟨l, by simp [l], fun c hc => ?_⟩
    obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hc
    have ht := (triples_spec _ _).mp hs j hj
    rw [List.getD_eq_getElem i.2 [] hj, e] at ht
    obtain ⟨a, b, d, rfl⟩ := List.length_eq_three.mp (hw c hc).1
    have hb : ∀ x y z u w r t f : Bool, Both (x == u) (y == w) (z == r) t f →
        (x ^^ f) = u ∨ (y ^^ f) = w ∨ (z ^^ f) = r := by
      unfold Both
      decide
    have hl := (hw _ hc).2.1
    simp only [CNFClause.satisfies_cons, CNFClause.satisfies_nil, CNFLiteral.satisfies_def,
      or_false, hv a.1 (hl a (by simp)), hv b.1 (hl b (by simp)), hv d.1 (hl d (by simp))]
    exact hb _ _ _ _ _ _ (σ (Nat.pair 1 j)) _ ht

private def valid (i : MonotoneThreeSatInstance) : Bool :=
  i.2.all fun c => decide (c.length = 3) && (c.all fun l => decide (l.1 < i.1)) &&
    ((c.all fun l => l.2) || (c.all fun l => !l.2))

private theorem valid_iff (i : MonotoneThreeSatInstance) :
    valid i = true ↔ MonotoneThreeSat.WellFormed i := by
  simp [valid, List.all_eq_true, MonotoneThreeSat.WellFormed, and_assoc]

private def reject : L21LabelingFixedSpanInstance := (0, [(0, 0)])

private def reduce (K : ℕ) (i : MonotoneThreeSatInstance) : L21LabelingFixedSpanInstance :=
  if valid i then target K (triples i.2) else reject

private theorem reduce_iff (hk : 4 ≤ K) (i : MonotoneThreeSatInstance) :
    (MonotoneThreeSat.WellFormed i ∧ MonotoneThreeSatFeasible i) ↔
    (WellFormed (reduce K i) ∧ L21LabelingFixedSpanFeasible K (reduce K i)) := by
  by_cases h : valid i = true
  · have hw := (valid_iff i).mp h
    simp only [reduce, h, ↓reduceIte, hw, formed, true_and, split_correct i hw]
    exact ⟨fun hs => (good_of_realizable hk hs).elim fun _ g => feasible_of_good g,
      fun hf => (good_of_feasible hf).elim fun _ g => realizable_of_good hk g⟩
  · simp [reduce, h, ← valid_iff, WellFormed, reject]

/-! ### Polynomial time on the canonical encodings -/

open FrameLoop

section Raw

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem rawAll {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun x => (l x).all (p x) := by
  have step : PolyRaw (fun q : Bool × Bool => q.1 && q.2) :=
    PolyRaw.boolOp Bool.and PolyRaw.fst PolyRaw.snd
  have fold := PolyRaw.foldl step 1 (by intros; simp [PolyRaw.encode_bool])
  have eq (xs : List Bool) (b : Bool) : xs.foldl (· && ·) b = (b && xs.all id) := by
    induction xs generalizing b with
    | nil => simp
    | cons x xs ih => simp [ih, Bool.and_assoc]
  exact (((PolyRaw.const true).pair (PolyRaw.listMap hl hp)).comp fold).congr
    fun x => by simp [eq, List.all_map]

private theorem rawGet (d : β) {l : α → List β} {i : α → ℕ} (hl : PolyRaw l) (hi : PolyRaw i) :
    PolyRaw fun x => (l x).getD (i x) d := by
  have head : PolyRaw (fun l : List β => l.headD d) := by
    refine ⟨fun s => if s.isEmpty then bitEncode d else firstFrame s,
      polyIte polyIsEmpty (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst _)
        polyFirstFrame, fun l => ?_⟩
    cases l with
    | nil => rfl
    | cons x l =>
      have hn : (delimit (bitEncode x) ++ bitEncode l).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, List.length_append, length_delimit]
        omega
      simp [PolyRaw.encode_cons, hn]
  exact (((hl.pair hi).comp PolyRaw.dropTakeOne).comp head).congr fun x => by
    simp [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_drop,
      List.getD_eq_getElem?_getD]

private theorem left {f : α → β × γ} (h : PolyRaw f) : PolyRaw fun x => (f x).1 :=
  h.comp PolyRaw.fst

private theorem right {f : α → β × γ} (h : PolyRaw f) : PolyRaw fun x => (f x).2 :=
  h.comp PolyRaw.snd

private theorem rawLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun x => decide (f x < g x) := (hf.pair hg).comp PolyRaw.natLt

private theorem rawEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun x => decide (f x = g x) := (hf.pair hg).comp PolyRaw.natEq

private theorem rawPair {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun x => Nat.pair (f x) (g x) := by
  refine (PolyRaw.ite (rawLt hf hg) ((hg.natMul hg).natAdd hf)
    (((hf.natMul hf).natAdd hf).natAdd hg)).congr fun x => ?_
  simp [Nat.pair]

private theorem rawBit {p : α → Bool} (h : PolyRaw p) : PolyRaw fun x => (p x).toNat :=
  (PolyRaw.ite h (PolyRaw.const 1) (PolyRaw.const 0)).congr fun x => by cases p x <;> rfl

private theorem rawOrig {l : α → Lit} (hl : PolyRaw l) : PolyRaw fun x => orig (l x) :=
  (rawPair (PolyRaw.const 0) (left hl)).pair (right hl)

private theorem rawInput {cs : α → List Triple} {i j : α → ℕ}
    (hl : PolyRaw cs) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw fun x => input (cs x) (i x) (j x) := by
  have hc := rawGet default hl hi
  exact (PolyRaw.ite (rawEq hj (PolyRaw.const 1)) (left (right hc))
    (PolyRaw.ite (rawEq hj (PolyRaw.const 2)) (right (right hc)) (left hc))).congr
    fun x => by simp [input, pick]

private theorem rawSlot {i j : α → ℕ} (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw fun x => slot K (i x) (j x) :=
  (((PolyRaw.const (arity K)).natMul hi).natAdd hj).natAdd (PolyRaw.const 1)

end Raw

private theorem rawValid : PolyRaw valid := by
  unfold valid
  apply rawAll PolyRaw.snd
  apply PolyRaw.boolOp Bool.and
  · apply PolyRaw.boolOp Bool.and
    · exact rawEq (PolyRaw.snd.comp PolyRaw.length) (PolyRaw.const _)
    · exact rawAll PolyRaw.snd (rawLt (left PolyRaw.snd) (left (left PolyRaw.fst)))
  · apply PolyRaw.boolOp Bool.or
    · exact rawAll PolyRaw.snd (right PolyRaw.snd)
    · exact rawAll PolyRaw.snd (PolyRaw.boolOp (fun b _ => !b) (right PolyRaw.snd)
        (PolyRaw.const false))

private theorem rawTriples : PolyRaw triples := by
  unfold triples
  apply PolyRaw.listFlatMap PolyRaw.rangeLength
  have hc : PolyRaw fun p : CNF × ℕ => p.1.getD p.2 [] := rawGet [] PolyRaw.fst PolyRaw.snd
  have lit (k : ℕ) := rawOrig (rawGet default hc (PolyRaw.const k))
  have fresh (b : Bool) : PolyRaw fun p : CNF × ℕ => (Nat.pair 1 p.2, b) :=
    (rawPair (PolyRaw.const 1) PolyRaw.snd).pair (PolyRaw.const b)
  exact PolyRaw.cons ((lit 0).pair ((lit 1).pair (fresh true)))
    (PolyRaw.singleton ((fresh false).pair ((lit 2).pair (PolyRaw.const _))))

private theorem rawVars : PolyRaw vars := by
  unfold vars
  apply PolyRaw.listFlatMap PolyRaw.id
  exact PolyRaw.cons (left (left PolyRaw.snd)) (PolyRaw.cons (left (left (right PolyRaw.snd)))
    (PolyRaw.singleton (left (right (right PolyRaw.snd)))))

private theorem rawSlots (K : ℕ) : PolyRaw fun cs : List Triple => List.range (count K cs + 1) := by
  refine PolyRaw.range (g := fun cs : List Triple => count K cs + 1) ?_
    (Polynomial.C (arity K) * Polynomial.X + 1 + 1) ?_
  · exact (((PolyRaw.const (arity K)).natMul PolyRaw.length).natAdd (PolyRaw.const 1)).natAdd
      (PolyRaw.const 1)
  · intro cs
    simpa [count] using Nat.mul_le_mul_left (arity K) (PolyRaw.length_le_encode_list cs)

private theorem rawEmit (K : ℕ) : PolyRaw (emit K) := by
  unfold emit edges
  simp only [List.map_append, List.map_flatMap, List.map_cons, List.map_map, Function.comp_def,
    code]
  apply PolyRaw.append
  · apply PolyRaw.listFlatMap rawVars
    apply PolyRaw.listFlatMap (PolyRaw.fst.comp (rawSlots K))
    apply PolyRaw.cons
    · have hx : PolyRaw fun p : (List Triple × ℕ) × ℕ => p.1.2 := right PolyRaw.fst
      exact (rawPair (PolyRaw.const 0) (rawPair hx (rawPair PolyRaw.snd (PolyRaw.const 1)))).pair
        (rawPair (PolyRaw.const 0) (rawPair hx (rawPair (PolyRaw.snd.comp PolyRaw.succ)
          (PolyRaw.const 0))))
    apply PolyRaw.listFlatMap (PolyRaw.const [true, false])
    have hx : PolyRaw fun p : ((List Triple × ℕ) × ℕ) × Bool => p.1.1.2 := right (left PolyRaw.fst)
    have ht : PolyRaw fun p : ((List Triple × ℕ) × ℕ) × Bool => p.1.2 := right PolyRaw.fst
    have key := rawPair hx (rawPair ht (rawBit PolyRaw.snd))
    have hubId := rawPair (PolyRaw.const 0) key
    apply PolyRaw.cons (hubId.pair (rawPair (PolyRaw.const 1) key))
    apply PolyRaw.listMap (PolyRaw.const (List.range (K - 3)))
    exact (PolyRaw.fst.comp hubId).pair (rawPair (PolyRaw.const 2)
      (rawPair (PolyRaw.fst.comp hx) (rawPair (PolyRaw.fst.comp ht) PolyRaw.snd)))
  · apply PolyRaw.listFlatMap PolyRaw.rangeLength
    have hi : PolyRaw fun p : (List Triple × ℕ) × ℕ => p.1.2 := right PolyRaw.fst
    have name {α : Type} [BitstringEncoding α] {i j r : α → ℕ}
        (u : PolyRaw i) (v : PolyRaw j) (w : PolyRaw r) :=
      rawPair (PolyRaw.const 3) (rawPair u (rawPair v w))
    apply PolyRaw.append
    · apply PolyRaw.listFlatMap (PolyRaw.const (List.range (arity K)))
      have hl := rawInput (left PolyRaw.fst) hi PolyRaw.snd
      apply PolyRaw.cons
      · exact (rawPair (PolyRaw.const 1) (rawPair (left hl)
          (rawPair (rawSlot (K := K) hi PolyRaw.snd) (rawBit (right hl))))).pair
          (name hi PolyRaw.snd (PolyRaw.const 0))
      apply PolyRaw.listMap (PolyRaw.const (List.range (last K)))
      exact (name (PolyRaw.fst.comp hi) (right PolyRaw.fst) PolyRaw.snd).pair
        (name (PolyRaw.fst.comp hi) (right PolyRaw.fst) (PolyRaw.snd.comp PolyRaw.succ))
    · apply PolyRaw.listMap (PolyRaw.const (List.range (K - 1)))
      exact (name hi PolyRaw.snd (PolyRaw.const (last K))).pair (rawPair (PolyRaw.const 4) hi)

-- Both folds keep at most the bits of their input and initial accumulator: maximum
-- selects an existing entry, and duplicate removal adds each input edge at most once.
private theorem rawMax : PolyRaw fun p : ℕ × List ℕ => p.2.foldl max p.1 := by
  have hm : PolyRaw fun p : ℕ × ℕ => max p.1 p.2 :=
    (PolyRaw.ite PolyRaw.natLt PolyRaw.snd PolyRaw.fst).congr fun p => by
      by_cases h : p.1 < p.2
      · simp [h, max_eq_right h.le]
      · simp [h, max_eq_left (le_of_not_gt h)]
  have bound (m : ℕ) (xs : List ℕ) : (bitEncode (xs.foldl max m)).length ≤
      (bitEncode m).length + (bitEncode xs).length := by
    induction xs generalizing m with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons, PolyRaw.encode_cons, List.length_append, length_delimit]
      apply (ih _).trans
      rcases max_choice m x with e | e <;> rw [e] <;> omega
  refine PolyRaw.foldl hm Polynomial.X fun m xs => ?_
  rw [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit]
  exact (bound m xs).trans (by omega)

private theorem rawInsert : PolyRaw fun p : List Edge × Edge => insertEdge p.1 p.2 := by
  have ne : PolyRaw fun p : (List Edge × Edge) × Edge =>
      !(decide (p.1.2.1 = p.2.1) && decide (p.1.2.2 = p.2.2)) :=
    PolyRaw.boolOp (fun b c => !(b && c))
      (rawEq (left (right PolyRaw.fst)) (left PolyRaw.snd))
      (rawEq (right (right PolyRaw.fst)) (right PolyRaw.snd))
  have hs : PolyRaw fun p : List Edge × Edge => p.1.all fun e =>
      !(decide (p.2.1 = e.1) && decide (p.2.2 = e.2)) := rawAll PolyRaw.fst ne
  refine (PolyRaw.ite hs (PolyRaw.cons PolyRaw.snd PolyRaw.fst) PolyRaw.fst).congr ?_
  rintro ⟨es, e⟩
  have h : (es.all fun d => !(decide (e.1 = d.1) && decide (e.2 = d.2))) = true ↔ e ∉ es := by
    rw [List.all_eq_true]
    constructor
    · intro he hm
      simpa using he e hm
    · intro hn d hd
      have he : e ≠ d := by rintro rfl; contradiction
      simp [Prod.ext_iff] at he ⊢
      tauto
  simp only [insertEdge, List.contains_iff_mem, h, ite_not]

private theorem rawPack : PolyRaw pack := by
  have bound (l es : List Edge) : (bitEncode (es.foldl insertEdge l)).length ≤
      (bitEncode l).length + (bitEncode es).length := by
    induction es generalizing l with
    | nil => simp
    | cons e es ih =>
      rw [List.foldl_cons, PolyRaw.encode_cons, List.length_append]
      apply (ih _).trans
      rw [insertEdge]
      split
      · omega
      · rw [PolyRaw.encode_cons, List.length_append]
        omega
  have hd := PolyRaw.foldl rawInsert Polynomial.X (by
    intro l es
    rw [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit]
    exact (bound l es).trans (by omega))
  have he : PolyRaw ends := by
    unfold ends
    apply PolyRaw.listFlatMap PolyRaw.id
    exact PolyRaw.cons (left PolyRaw.snd) (PolyRaw.singleton (right PolyRaw.snd))
  exact (((PolyRaw.const 0).pair he |>.comp rawMax).comp PolyRaw.succ).pair
    ((PolyRaw.nil.pair PolyRaw.id).comp hd)

private theorem rawReduce (K : ℕ) : PolyRaw (reduce K) :=
  PolyRaw.ite rawValid (((PolyRaw.snd.comp rawTriples).comp (rawEmit K)).comp rawPack)
    (PolyRaw.const reject)

/-- **SAT reduces to L(2,1)-LABELING WITH FIXED SPAN `K` for every fixed `K ≥ 4`.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Fiala, Kloks and Kratochvíl (2001). -/
public theorem satDec_polyManyOneRed_l21LabelingFixedSpan (K : ℕ) (_hK : 4 ≤ K) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (l21LabelingFixedSpanDec K) := by
  refine Cslib.Complexity.PolyManyOneRed.trans (MonotoneThreeSat.monotoneThreeSat_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨fun x => bitEncode ((bitDecode (α := MonotoneThreeSatInstance) x).elim reject (reduce K)),
      (PolyRaw.decodeElim
        (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
          (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
        (polyDecodable_prod polyDecodable_nat (polyDecodable_list
          (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_bool))))
        (rawReduce K) reject).comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode,
      fun x => ?_⟩
  cases hx : bitDecode (α := MonotoneThreeSatInstance) x with
  | none => simp [monotoneThreeSatDec, l21LabelingFixedSpanDec, hx, reject, WellFormed]
  | some i =>
    simp only [monotoneThreeSatDec, l21LabelingFixedSpanDec, hx, Option.elim_some,
      bitDecode_bitEncode]
    exact decide_eq_decide.mpr (reduce_iff _hK i)

end MetaMathlibExt.Complexity.NPComplete.L21LabelingFixedSpan
