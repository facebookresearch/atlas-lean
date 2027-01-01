/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.OrientedColoringDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import Mathlib.Data.Fin.VecNotation
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to oriented coloring

A tournament on four vertices gives three classes of colors for opposite positions of a
directed 10-cycle. The reduction replaces each edge of the graph produced by the SAT-to-3-COLOR
reduction with such a cycle and includes the tournament as a palette. Additional palette vertices
are ordered so that none can occur in a directed closed walk. The edge replacement is computed
by bounded iteration on the encoded edge list.

## Main result

`MetaMathlibExt.Complexity.NPComplete.OrientedColoring.satDec_polyManyOneRed_orientedColoring`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientedColoring

open Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe)

private abbrev Arc := ℕ × ℕ

private def core (a b : ℕ) : Bool :=
  ([(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 0)] : List Arc).contains (a, b)

private def direction (a b : ℕ) : Bool := if a < 4 then core a b else decide (b < a)

private theorem core_bounded {a b : ℕ} (h : core a b) : a < 4 ∧ b < 4 := by
  simp [core] at h
  grind

private theorem core_orientation :
    ∀ a b : Fin 4, core a b = !(core b a) ↔ a ≠ b := by decide

private theorem direction_cases {a b : ℕ} (hne : a ≠ b) :
    direction a b = !(direction b a) := by
  by_cases ha : a < 4 <;> by_cases hb : b < 4
  · simpa [direction, ha, hb] using
      (core_orientation ⟨a, ha⟩ ⟨b, hb⟩).2 (fun h => hne (congrArg Fin.val h))
  · have hc : core a b = false := Bool.eq_false_iff.mpr (fun h => hb (core_bounded h).2)
    simp [direction, ha, hb, hc, show a < b by omega]
  · have hc : core b a = false := Bool.eq_false_iff.mpr (fun h => ha (core_bounded h).2)
    simp [direction, ha, hb, hc, show b < a by omega]
  · rw [direction, direction, ite_eq_right ha, ite_eq_right hb]
    rcases lt_or_gt_of_ne hne with hab | hba
    · simp [hab, not_lt_of_ge hab.le]
    · simp [hba, not_lt_of_ge hba.le]

private theorem direction_irrefl (a : ℕ) : direction a a = false := by
  by_cases ha : a < 4
  · have hc : ∀ i : Fin 4, core i i = false := by decide
    simpa [direction, ha] using hc ⟨a, ha⟩
  · simp [direction, ha]

private theorem direction_antisymm {a b : ℕ} (h : direction a b) : ¬ direction b a := by
  have hne : a ≠ b := fun he => by simp [he, direction_irrefl] at h
  rw [direction_cases hne] at h
  simpa using h

private def palette (k : ℕ) : List Arc :=
  (List.range k ×ˢ List.range k).filter fun e => direction e.1 e.2

private theorem mem_palette {k a b : ℕ} :
    (a, b) ∈ palette k ↔ a < k ∧ b < k ∧ direction a b := by
  simp only [palette, List.mem_filter, List.mem_product, List.mem_range, and_assoc]

private def original (k u : ℕ) : ℕ := k + 16 * u

private def cycleVertex (k c u v : ℕ) (p : Fin 10) : ℕ :=
  if p.val = 0 then original k u else if p.val = 5 then original k v else original k c + p.val

private def cycle (k c u v : ℕ) : List Arc :=
  (List.finRange 10).map fun p => (cycleVertex k c u v p, cycleVertex k c u v (p + 1))

private def cycles (k : ℕ) : ℕ → List Arc → List Arc
  | _, [] => []
  | c, (u, v) :: es => cycle k c u v ++ cycles k (c + 3) es

private def instanceOf (k n : ℕ) (es : List Arc) : OrientedColoringInstance :=
  (original k (n + 3 * es.length), palette k ++ cycles k n es)

private theorem cycleVertex_zero (k c u v : ℕ) : cycleVertex k c u v 0 = original k u := rfl
private theorem cycleVertex_five (k c u v : ℕ) : cycleVertex k c u v 5 = original k v := rfl

private theorem cycleVertex_injective {k c u v : ℕ} (hu : u < c) (hv : v < c) (hne : u ≠ v) :
    Function.Injective (cycleVertex k c u v) := by
  intro a b h
  apply Fin.ext
  simp only [cycleVertex, original] at h
  split_ifs at h <;> omega

private theorem cycleVertex_bounds {k c u v : ℕ} (hu : u < c) (hv : v < c) (p : Fin 10) :
    k ≤ cycleVertex k c u v p ∧ cycleVertex k c u v p < original k (c + 3) := by
  have hp := p.isLt
  unfold cycleVertex original
  split_ifs <;> omega

private theorem cycleVertex_lower {k c u v : ℕ} {p : Fin 10}
    (h : cycleVertex k c u v p < original k c) : p = 0 ∨ p = 5 := by
  unfold cycleVertex at h
  split at h
  · exact Or.inl (Fin.ext (by assumption))
  split at h
  · exact Or.inr (Fin.ext (by assumption))
  · omega

private theorem mem_cycle {k c u v : ℕ} {e : Arc} :
    e ∈ cycle k c u v ↔ ∃ p : Fin 10,
      (cycleVertex k c u v p, cycleVertex k c u v (p + 1)) = e := by
  simp [cycle]

private theorem cycles_good (k n : ℕ) (es : List Arc) (c : ℕ) (hn : n ≤ c)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (cycles k c es).Nodup ∧ ∀ e ∈ cycles k c es,
      (original k c ≤ e.1 ∨ original k c ≤ e.2) ∧
      (k ≤ e.1 ∧ e.1 < original k (c + 3 * es.length)) ∧
      (k ≤ e.2 ∧ e.2 < original k (c + 3 * es.length)) ∧ e.1 ≠ e.2 ∧ e.swap ∉ cycles k c es := by
  induction es generalizing c with
  | nil => simp [cycles]
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    obtain ⟨hu, hv, hne⟩ := hb (u, v) (by simp)
    dsimp at hu hv hne
    have htail := ih (c + 3) (by omega) (fun e he => hb e (by simp [he]))
    have inj := cycleVertex_injective (k := k) (hu.trans_le hn) (hv.trans_le hn) hne
    have bounds := cycleVertex_bounds (k := k) (hu.trans_le hn) (hv.trans_le hn)
    have hn₁ : ∀ p : Fin 10, p ≠ p + 1 := by decide
    have hn₂ : ∀ p : Fin 10, p ≠ p + 1 + 1 := by decide
    have hfresh : ∀ p : Fin 10, (p = 0 ∨ p = 5) → ¬ (p + 1 = 0 ∨ p + 1 = 5) := by decide
    have hsep : ∀ a ∈ cycle k c u v, ∀ b ∈ cycles k (c + 3) es, a ≠ b ∧ a.swap ≠ b := by
      intro a ha b hb
      obtain ⟨p, rfl⟩ := mem_cycle.mp ha
      have h₀ := bounds p
      have h₁ := bounds (p + 1)
      have h₂ := (htail.2 b hb).1
      simp only [ne_eq, Prod.swap_prod_mk]
      grind
    refine ⟨List.nodup_append.mpr ⟨(List.nodup_finRange _).map (fun a b h =>
      inj (congrArg Prod.fst h)), htail.1, ?_⟩, ?_⟩
    · intro a ha b hb
      exact (hsep a ha b hb).1
    · intro a ha
      simp only [cycles, List.mem_append, not_or] at ha ⊢
      have ht : original k (c + 3 * ((u, v) :: es).length) =
          original k (c + 3 + 3 * es.length) := by simp [original]; omega
      rw [ht]
      rcases ha with ha | ha
      · obtain ⟨p, rfl⟩ := mem_cycle.mp ha
        have low : original k c ≤ cycleVertex k c u v p ∨
            original k c ≤ cycleVertex k c u v (p + 1) := by
          by_contra! hs
          exact hfresh p (cycleVertex_lower hs.1) (cycleVertex_lower hs.2)
        have h₀ := bounds p
        have h₁ := bounds (p + 1)
        refine ⟨low, ⟨h₀.1, by unfold original at *; omega⟩,
          ⟨h₁.1, by unfold original at *; omega⟩, fun h => hn₁ p (inj h), ?_, ?_⟩
        · intro h
          obtain ⟨q, hq⟩ := mem_cycle.mp h
          have hpq := inj (congrArg Prod.fst hq)
          have hqp := inj (congrArg Prod.snd hq)
          exact hn₂ p (hpq ▸ hqp.symm)
        · exact fun he => (hsep _ (mem_cycle.mpr ⟨p, rfl⟩) _ he).2 rfl
      · obtain ⟨h, h₁, h₂, hne, hrev⟩ := htail.2 a ha
        refine ⟨?_, h₁, h₂, hne, ?_, hrev⟩
        · unfold original at *; omega
        · intro hr
          exact (hsep a.swap hr a ha).2 (Prod.swap_swap a)

private theorem instanceOf_wellFormed {k n : ℕ} {es : List Arc}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    WellFormed (instanceOf k n es) := by
  have hc := cycles_good k n es n le_rfl hb
  have sep : ∀ a ∈ palette k, ∀ b ∈ cycles k n es, a ≠ b ∧ a.swap ≠ b := by
    rintro ⟨a, b⟩ hab ⟨d, e⟩ hde
    have h₁ := mem_palette.mp hab
    have h₂ := (hc.2 (d, e) hde).2
    simp only [Prod.swap_prod_mk, ne_eq, Prod.mk.injEq]
    grind
  refine ⟨List.nodup_append.mpr ⟨(List.nodup_range.product List.nodup_range).filter _,
    hc.1, fun a ha b hb => (sep a ha b hb).1⟩, ?_⟩
  rintro ⟨a, b⟩ h
  simp only [instanceOf, List.mem_append, not_or] at h ⊢
  rcases h with h | h
  · obtain ⟨ha, hb, hd⟩ := mem_palette.mp h
    refine ⟨by unfold original; omega, by unfold original; omega,
      fun he => by simp [he, direction_irrefl] at hd,
      fun hr => direction_antisymm hd (mem_palette.mp hr).2.2,
      fun hr => (sep _ h _ hr).2 rfl⟩
  · obtain ⟨_, ha, hb, hne, hrev⟩ := hc.2 _ h
    exact ⟨ha.2, hb.2, hne, fun hr => (sep _ hr _ h).2 rfl, hrev⟩

private def representative (a : Fin 3) : Fin 4 := if a = 2 then 3 else ⟨a.val, by omega⟩

private def colorClass (a : Fin 4) : Fin 3 := if a = 3 then 2 else if a = 0 then 0 else 1

private def walk : ℕ → Fin 4 → Fin 4 → Bool
  | 0, a, b => a == b
  | m + 1, a, b => (List.finRange 4).any fun c => core a c && walk m c b

private theorem walk_of_steps (g : ℕ → Fin 4) (n : ℕ)
    (h : ∀ i < n, core (g i) (g (i + 1))) : walk n (g 0) (g n) := by
  induction n generalizing g with
  | zero => simp [walk]
  | succ n ih =>
    exact List.any_eq_true.mpr ⟨g 1, List.mem_finRange _, Bool.and_eq_true_iff.mpr
      ⟨h 0 (by omega), ih (fun i => g (i + 1)) fun i hi =>
        h (i + 1) (by omega)⟩⟩

private theorem walk_classes :
    ∀ a b : Fin 4, walk 5 a b → walk 5 b a → colorClass a ≠ colorClass b := by decide

private def cycleColors (a b : Fin 3) : Fin 10 → Fin 4 :=
  if a = 0 then
    if b = 1 then ![0, 1, 2, 3, 0, 1, 3, 0, 1, 3] else ![0, 1, 3, 0, 1, 3, 0, 1, 2, 3]
  else if a = 1 then
    if b = 0 then ![1, 3, 0, 1, 3, 0, 1, 2, 3, 0] else ![1, 2, 3, 0, 1, 3, 0, 1, 3, 0]
  else
    if b = 0 then ![3, 0, 1, 2, 3, 0, 1, 3, 0, 1] else ![3, 0, 1, 3, 0, 1, 2, 3, 0, 1]

set_option maxRecDepth 2048 in
private theorem cycleColors_spec :
    ∀ a b : Fin 3, a ≠ b → cycleColors a b 0 = representative a ∧
      cycleColors a b 5 = representative b ∧
      ∀ p : Fin 10, core (cycleColors a b p) (cycleColors a b (p + 1)) := by decide

private theorem position_succ (n : ℕ) : Fin.ofNat 10 (n + 1) = Fin.ofNat 10 n + 1 := by
  apply Fin.ext
  change (n + 1) % 10 = (n % 10 + 1) % 10
  omega

private theorem cycle_core {f : Fin 10 → ℕ} (h : ∀ p, direction (f p) (f (p + 1))) :
    ∀ p, f p < 4 := by
  have step (p : Fin 10) : f (p + 1) - 3 ≤ f p - 3 := by
    have hp := h p
    unfold direction at hp
    split at hp
    · have := (core_bounded hp).2
      omega
    · simp only [decide_eq_true_eq] at hp
      omega
  have chain (n : ℕ) (p : Fin 10) : f (p + Fin.ofNat 10 n) - 3 ≤ f p - 3 := by
    induction n with
    | zero => simp
    | succ n ih => simpa only [position_succ, add_assoc] using
        (step (p + Fin.ofNat 10 n)).trans ih
  intro p
  by_contra hp
  have hp' : f (p + 1) < f p := by simpa [direction, hp] using h p
  have hr := chain 9 (p + 1)
  rw [add_assoc, (by decide : (1 : Fin 10) + Fin.ofNat 10 9 = 0), add_zero] at hr
  omega

private theorem cycles_colorable {k n : ℕ} {es : List Arc} (hk : 4 ≤ k)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (f : ℕ → Fin 3) (hf : ColProper f es)
    (c : ℕ) (hn : n ≤ c) (g : ℕ → Fin k)
    (hg : ∀ u < n, (g (original k u)).val = representative (f u)) :
    ∃ g' : ℕ → Fin k, (∀ x < original k c, g' x = g x) ∧
      ∀ e ∈ cycles k c es, direction (g' e.1) (g' e.2) := by
  classical
  induction es generalizing c g with
  | nil => exact ⟨g, fun _ _ => rfl, by simp [cycles]⟩
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    obtain ⟨hu, hv, hne⟩ := hb (u, v) (by simp)
    dsimp at hu hv hne
    have spec := cycleColors_spec (f u) (f v) (hf (u, v) (by simp))
    let loc (p : Fin 10) : Fin k := Fin.castLE hk (cycleColors (f u) (f v) p)
    let paint := Function.extend (cycleVertex k c u v) loc g
    have atVertex (p : Fin 10) : paint (cycleVertex k c u v p) = loc p :=
      (cycleVertex_injective (hu.trans_le hn) (hv.trans_le hn) hne).extend_apply _ _ _
    have agree (x : ℕ) (hx : x < original k c) : paint x = g x := by
      by_cases h : x ∈ Set.range (cycleVertex k c u v)
      · obtain ⟨p, rfl⟩ := h
        rw [atVertex]
        rcases cycleVertex_lower hx with rfl | rfl
        · apply Fin.ext
          simpa [loc, spec.1, cycleVertex_zero] using (hg u hu).symm
        · apply Fin.ext
          simpa [loc, spec.2.1, cycleVertex_five] using (hg v hv).symm
      · exact Function.extend_apply' _ _ _ h
    obtain ⟨out, hout, harc⟩ := ih (fun e he => hb e (by simp [he]))
      (fun e he => hf e (by simp [he])) (c + 3) (by omega) paint
      (fun w hw => by rw [agree _ (by unfold original; omega)]; exact hg w hw)
    refine ⟨out, fun x hx => (hout x (by unfold original at *; omega)).trans (agree x hx), ?_⟩
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨p, rfl⟩ := mem_cycle.mp he
      have hbound := cycleVertex_bounds (k := k) (hu.trans_le hn) (hv.trans_le hn)
      change direction (out (cycleVertex k c u v p)) (out (cycleVertex k c u v (p + 1)))
      rw [hout _ (hbound p).2, hout _ (hbound (p + 1)).2, atVertex, atVertex]
      have hl : (loc p).val < 4 := (cycleColors (f u) (f v) p).isLt
      simpa [direction, hl, loc] using spec.2.2 p
    · exact harc e he

private theorem cycles_include (k c : ℕ) (es : List Arc) (e : Arc) (he : e ∈ es) :
    ∃ d, cycle k d e.1 e.2 ⊆ cycles k c es := by
  induction es generalizing c with
  | nil => simp at he
  | cons a es ih =>
    obtain ⟨u, v⟩ := a
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨c, fun _ h => List.mem_append_left _ h⟩
    · obtain ⟨d, hd⟩ := ih (c + 3) he
      exact ⟨d, fun _ h => List.mem_append_right _ (hd h)⟩

set_option maxHeartbeats 1000000 in
-- Reindex the target tournament by its palette and extract both halves of each cycle.
private theorem feasible_iff {k n : ℕ} {es : List Arc} (hk : 4 ≤ k)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    OrientedColoringFeasible k (instanceOf k n es) ↔ ∃ f, ColProper f es := by
  classical
  constructor
  · rintro ⟨T, g, hirr, hanti, hg⟩
    let pins (i : Fin k) := g i.val
    have arc {i j : Fin k} (h : direction i j) : T.Adj (pins i) (pins j) :=
      hg (i, j) (List.mem_append_left _ (mem_palette.mpr ⟨i.isLt, j.isLt, h⟩))
    have pins_inj : Function.Injective pins := by
      intro i j hij
      by_contra hne
      have hor := direction_cases (a := i.val) (b := j.val) (fun h => hne (Fin.ext h))
      cases hd : direction i j
      · have h : direction j i := by simpa [hd, Bool.not_eq_false] using hor.symm
        exact hirr _ (hij ▸ arc h)
      · exact hirr _ (hij ▸ arc hd)
    let eqv := Equiv.ofBijective pins ⟨pins_inj, Finite.surjective_of_injective pins_inj⟩
    let f (x : ℕ) := eqv.symm (g x)
    have follows : ∀ e ∈ (instanceOf k n es).2, direction (f e.1) (f e.2) := by
      intro e he
      have ha : T.Adj (pins (f e.1)) (pins (f e.2)) := by
        change T.Adj (eqv (eqv.symm (g e.1))) (eqv (eqv.symm (g e.2)))
        simpa using hg e he
      by_contra hd
      by_cases hij : f e.1 = f e.2
      · exact hirr _ (hij ▸ ha)
      have hor := direction_cases (a := (f e.1).val) (b := (f e.2).val) (fun h => hij (Fin.ext h))
      have hrev : direction (f e.2) (f e.1) := by
        simpa [Bool.eq_false_iff.mpr hd, Bool.not_eq_false] using hor.symm
      exact hanti _ _ ha (arc hrev)
    refine ⟨fun u => colorClass ⟨(f (original k u)).val % 4, Nat.mod_lt _ (by decide)⟩, ?_⟩
    rintro ⟨u, v⟩ he
    obtain ⟨d, hd⟩ := cycles_include k n es (u, v) he
    let labels (p : Fin 10) := (f (cycleVertex k d u v p)).val
    have steps (p : Fin 10) : direction (labels p) (labels (p + 1)) :=
      follows _ (List.mem_append_right _ (hd (mem_cycle.mpr ⟨p, rfl⟩)))
    have hcore := cycle_core steps
    let trace (p : Fin 10) : Fin 4 := ⟨labels p, hcore p⟩
    have trace_step (p : Fin 10) : core (trace p) (trace (p + 1)) := by
      simpa [trace, direction, hcore p] using steps p
    have out : walk 5 (trace 0) (trace 5) :=
      walk_of_steps (fun i => trace (Fin.ofNat 10 i)) 5 (fun i _ => by
        simpa only [position_succ] using trace_step (Fin.ofNat 10 i))
    have back : walk 5 (trace 5) (trace 0) :=
      walk_of_steps (fun i => trace (5 + (Fin.ofNat 10 i))) 5 (fun i _ => by
        simpa only [position_succ, add_assoc] using trace_step (5 + (Fin.ofNat 10 i)))
    have h0 : (f (original k u)).val < 4 := hcore 0
    have h5 : (f (original k v)).val < 4 := hcore 5
    simpa only [trace, labels, cycleVertex_zero, cycleVertex_five, Nat.mod_eq_of_lt h0,
      Nat.mod_eq_of_lt h5] using walk_classes _ _ out back
  · rintro ⟨f, hf⟩
    let base (x : ℕ) : Fin k :=
      if hx : x < k then ⟨x, hx⟩ else Fin.castLE hk (representative (f ((x - k) / 16)))
    have init (u : ℕ) (hu : u < n) : (base (original k u)).val = representative (f u) := by
      have hn : ¬ original k u < k := by unfold original; omega
      have he : (original k u - k) / 16 = u := by unfold original; omega
      simp [base, hn, he]
    obtain ⟨g, hagree, harcs⟩ := cycles_colorable hk hb f hf n le_rfl base init
    refine ⟨⟨fun a b => direction a b⟩, g, fun a => by simp [direction_irrefl],
      fun a b => direction_antisymm, ?_⟩
    rintro ⟨a, b⟩ he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨ha, hb, hab⟩ := mem_palette.mp he
      change direction (g a) (g b)
      rw [hagree a (by unfold original; omega), hagree b (by unfold original; omega)]
      simpa [base, ha, hb] using hab
    · exact harcs _ he

open GraphColoring.Hardness (convF_encodeE gad gadget)
open GraphColoring.Transducer (convF isPolyTime_convF)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)

private abbrev Bits := List Bool

private theorem polyId : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyAfter (n : ℕ) : IsPolyTime (afterFrame^[n]) := by
  induction n with
  | zero => exact polyId
  | succ n ih =>
    simpa only [Function.iterate_succ, Function.comp_def] using polyAfterFrame.comp ih

private theorem after_arcs (as : List Arc) (r : Bits) :
    afterFrame^[as.length] (bitEncode as ++ r) = r := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simpa only [List.length_cons, Function.iterate_succ_apply, bitEncode_cons, List.append_assoc,
      afterFrame_delimit] using ih

private def emitCycle (k : ℕ) (x : Bits) : Bits :=
  let e := firstFrame x
  let u := decodeNat (firstFrame e)
  let c := decodeNat (afterFrame e)
  let v := decodeNat (afterFrame (firstFrame (afterFrame^[5] x)))
  bitEncode (cycle k c u v)

private theorem polyVertex {c u v : Bits → Bits} (hc : IsPolyTime c) (hu : IsPolyTime u)
    (hv : IsPolyTime v) (k : ℕ) (p : Fin 10) :
    IsPolyTime fun x => encodeNat (cycleVertex k (decodeNat (c x)) (decodeNat (u x))
      (decodeNat (v x)) p) := by
  have polyLabel {a : Bits → Bits} (ha : IsPolyTime a) (j : ℕ) :
      IsPolyTime fun x => encodeNat (original k (decodeNat (a x)) + j) := by
    have h := polyEncodeAdd (polyConst (encodeNat (k + j)))
      (polyEncodeMul (polyConst (encodeNat 16)) ha)
    simpa [original, Computability.decode_encodeNat, Nat.add_right_comm] using h
  unfold cycleVertex
  split
  · simpa only [Nat.add_zero] using polyLabel hu 0
  split
  · simpa only [Nat.add_zero] using polyLabel hv 0
  · exact polyLabel hc p.val

private theorem polyEmitCycle (k : ℕ) : IsPolyTime (emitCycle k) := by
  have hc := polyFirstFrame.comp polyAfterFrame
  have hu := polyFirstFrame.comp polyFirstFrame
  have hv := ((polyAfter 5).comp polyFirstFrame).comp polyAfterFrame
  have go (ps : List (Fin 10)) : IsPolyTime fun x =>
      bitEncode (ps.map fun p =>
        (cycleVertex k (decodeNat (afterFrame (firstFrame x)))
          (decodeNat (firstFrame (firstFrame x)))
          (decodeNat (afterFrame (firstFrame (afterFrame^[5] x)))) p,
        cycleVertex k (decodeNat (afterFrame (firstFrame x)))
          (decodeNat (firstFrame (firstFrame x)))
          (decodeNat (afterFrame (firstFrame (afterFrame^[5] x)))) (p + 1))) := by
    induction ps with
    | nil => exact polyConst []
    | cons p ps ih =>
      simp only [List.map_cons, bitEncode_cons]
      exact polyPack (polyPack (polyVertex hc hu hv k p) (polyVertex hc hu hv k (p + 1))) ih
  exact go _

private theorem emitCycle_spec (k c u v : ℕ) (r : Bits) :
    emitCycle k (bitEncode (gadget u v c) ++ r) = bitEncode (cycle k c u v) := by
  have pair (a b : ℕ) : bitEncode (a, b) = delimit (encodeNat a) ++ encodeNat b := rfl
  simp only [emitCycle, gadget, bitEncode_cons, List.append_assoc, firstFrame_delimit,
    Function.iterate_succ_apply, Function.iterate_zero_apply, afterFrame_delimit, pair,
    decode_encodeNat]

private theorem label_size (k a j : ℕ) (hj : j < 16) :
    (original k a + j).size ≤ a.size + k + 4 := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hpos : 0 < 16 * 2 ^ a.size := by positivity
  calc
    original k a + j < 16 * 2 ^ a.size + k := by unfold original; omega
    _ ≤ 16 * 2 ^ a.size + (16 * 2 ^ a.size) * k := by
      gcongr
      exact Nat.le_mul_of_pos_left _ hpos
    _ = (16 * 2 ^ a.size) * (k + 1) := by ring
    _ ≤ (16 * 2 ^ a.size) * 2 ^ k := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
    _ = 2 ^ (a.size + k + 4) := by simp only [pow_add]; ring

private theorem encode_length_le (es : List Arc) (s : ℕ)
    (h : ∀ e ∈ es, e.1.size ≤ s ∧ e.2.size ≤ s) :
    (bitEncode es).length ≤ es.length * (6 * s + 3) := by
  induction es with
  | nil => simp; rfl
  | cons e es ih =>
    have he := h e (by simp)
    have hr := ih (fun e he => h e (by simp [he]))
    simp only [bitEncode_cons, List.length_append, length_delimit,
      BinaryNatEncoding.bitEncode_pair_nat_length, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private def expansion (k : ℕ) : ℕ := 100 * (k + 6)

private theorem cycle_length_le (k c u v : ℕ) :
    (bitEncode (cycle k c u v)).length ≤ expansion k * (bitEncode (gadget u v c)).length := by
  let l := (bitEncode (gadget u v c)).length
  have hraw : u.size ≤ l ∧ v.size ≤ l ∧ c.size ≤ l ∧ 1 ≤ l := by
    simp only [l, gadget, bitEncode_cons, List.length_append, length_delimit,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have pos (p : Fin 10) : (cycleVertex k c u v p).size ≤ l + k + 4 := by
    have hp := p.isLt
    unfold cycleVertex
    split_ifs
    · have h := label_size k u 0 (by decide)
      rw [Nat.add_zero] at h
      omega
    · have h := label_size k v 0 (by decide)
      rw [Nat.add_zero] at h
      omega
    · have := label_size k c p.val (by omega)
      omega
  have h := encode_length_le (cycle k c u v) (l + k + 4) (fun e he => by
    obtain ⟨p, rfl⟩ := mem_cycle.mp he
    exact ⟨pos p, pos (p + 1)⟩)
  have hlen : (cycle k c u v).length = 10 := by simp [cycle]
  rw [hlen] at h
  have hk : k ≤ k * l := Nat.le_mul_of_pos_right _ (by omega)
  change (bitEncode (cycle k c u v)).length ≤ expansion k * l
  unfold expansion
  nlinarith [hraw.2.2.2]

-- A framed reserve consumes space alongside each input frame to pay for the emitted bits.
private def zeroPairs (n : ℕ) : Bits := (List.replicate n [true, false]).flatten

private theorem zeroPairs_add (a b : ℕ) : zeroPairs (a + b) = zeroPairs a ++ zeroPairs b := by
  simp only [zeroPairs, List.replicate_add, List.flatten_append]

private theorem zeroPairs_close (n : ℕ) :
    zeroPairs n ++ [false] = delimit (List.replicate n false) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa [zeroPairs, List.replicate_succ, delimit] using
      congrArg (fun x => true :: false :: x) ih

private def reserve (b : ℕ) : Bits → Bits :=
  blocks (zeroPairs b) (fun _ => zeroPairs b) (fun _ => [false])

private theorem reserve_frame (b : ℕ) (p r : Bits) :
    reserve b (delimit p ++ r) =
      delimit (List.replicate (b * (p.length + 1)) false) ++ reserve b r := by
  have hz : p.flatMap (fun _ => zeroPairs b) = zeroPairs (b * p.length) := by
    induction p with
    | nil => rfl
    | cons x p ih =>
      rw [List.flatMap_cons, List.length_cons, ih, Nat.mul_succ,
        Nat.add_comm (b * p.length) b, zeroPairs_add]
  simp only [reserve, blocks_frame, hz, Nat.mul_succ,
    Nat.add_comm (b * p.length) b, ← zeroPairs_close, zeroPairs_add, List.append_assoc]

private theorem reserve_arcs (b : ℕ) (as : List Arc) (r : Bits) :
    afterFrame^[as.length] (reserve b (bitEncode as ++ r)) = reserve b r ∧
      (reserve b r).length + b * (bitEncode as).length ≤
        (reserve b (bitEncode as ++ r)).length := by
  induction as with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons a as ih =>
    simp only [List.length_cons, bitEncode_cons, List.append_assoc, reserve_frame,
      Function.iterate_succ_apply, afterFrame_delimit]
    refine ⟨ih.1, ?_⟩
    simp only [List.length_append, length_delimit, List.length_replicate, Nat.mul_add, Nat.mul_one]
    have h := ih.2
    simp only [Nat.mul_left_comm b 2]
    omega

private def tape (b : ℕ) (rows acc : Bits) : Bits :=
  delimit rows ++ (delimit (reserve b rows) ++ acc)

private def advance (k : ℕ) (x : Bits) : Bits :=
  let r := firstFrame x
  let candidate := delimit (afterFrame^[6] r) ++
    (delimit (afterFrame^[6] (firstFrame (afterFrame x))) ++
      (afterFrame (afterFrame x) ++ emitCycle k r))
  if r.isEmpty then x else if candidate.length ≤ x.length then candidate else []

private theorem polyAdvance (k : ℕ) : IsPolyTime (advance k) := by
  have next := polyPack (polyFirstFrame.comp (polyAfter 6))
    (polyPack ((polyAfterFrame.comp polyFirstFrame).comp (polyAfter 6))
      (polyAppend (polyAfterFrame.comp polyAfterFrame) (polyFirstFrame.comp (polyEmitCycle k))))
  have check := (polyPair polyId next).comp polyLengthLe
  unfold advance
  simpa only [Function.comp_apply, decide_eq_true_eq] using
    polyIte (polyFirstFrame.comp polyIsEmpty) polyId (polyIte check next (polyConst []))

private theorem advance_length (k : ℕ) (x : Bits) :
    (bitEncode (advance k x)).length ≤ (bitEncode x).length := by
  simp only [length_bitEncode_bits, advance]
  split_ifs <;> simp_all

private theorem tape_length (b : ℕ) (r acc : Bits) :
    (tape b r acc).length = 2 * r.length + 2 * (reserve b r).length + acc.length + 2 := by
  simp only [tape, List.length_append, length_delimit]
  omega

private theorem advance_gadget (k c u v : ℕ) (r acc : Bits) :
    advance k (tape (expansion k) (bitEncode (gadget u v c) ++ r) acc) =
      tape (expansion k) r (acc ++ bitEncode (cycle k c u v)) := by
  have hdrop : afterFrame^[6] (bitEncode (gadget u v c) ++ r) = r :=
    after_arcs (gadget u v c) r
  obtain ⟨hreserve, hspace⟩ := reserve_arcs (expansion k) (gadget u v c) r
  change afterFrame^[6] (reserve (expansion k) (bitEncode (gadget u v c) ++ r)) =
    reserve (expansion k) r at hreserve
  have hs : (bitEncode (gadget u v c) ++ r).isEmpty = false := by
    apply List.isEmpty_eq_false_iff.mpr
    apply List.ne_nil_of_length_pos
    simp only [gadget, bitEncode_cons, List.length_append, length_delimit]
    omega
  have hg := cycle_length_le k c u v
  have hbound : (tape (expansion k) r (acc ++ bitEncode (cycle k c u v))).length ≤
      (tape (expansion k) (bitEncode (gadget u v c) ++ r) acc).length := by
    rw [tape_length, tape_length, List.length_append, List.length_append]
    omega
  simp only [advance, tape, firstFrame_delimit, afterFrame_delimit, hs, Bool.false_eq_true,
    ↓reduceIte, hdrop, hreserve, emitCycle_spec]
  exact ite_eq_left hbound

private theorem encode_append (as bs : List Arc) :
    bitEncode (as ++ bs) = bitEncode as ++ bitEncode bs := by
  simp only [bitEncode_eq_flatMap, List.flatMap_append]

private theorem iterate_cycles (k c : ℕ) (es : List Arc) (acc : Bits) (m : ℕ)
    (hm : es.length ≤ m) :
    (advance k)^[m] (tape (expansion k) (bitEncode (gad c es)) acc) =
      tape (expansion k) [] (acc ++ bitEncode (cycles k c es)) := by
  induction es generalizing c acc m with
  | nil =>
    rw [cycles, gad, show bitEncode ([] : List Arc) = [] from rfl, List.append_nil]
    apply Function.iterate_fixed
    simp [advance, tape]
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    cases m with
    | zero => simp at hm
    | succ m =>
      rw [Function.iterate_succ_apply, gad, encode_append, advance_gadget,
        ih (c + 3) _ m (by simpa using hm), cycles, encode_append, List.append_assoc]

private theorem gad_length_le_code (c : ℕ) (es : List Arc) :
    es.length ≤ (bitEncode (gad c es)).length := by
  induction es generalizing c with
  | nil => simp
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    have hr := ih (c + 3)
    have h : 0 < (bitEncode (gadget u v c)).length := by
      simp [gadget, bitEncode_cons, length_delimit]
    rw [gad, encode_append, List.length_append, List.length_cons]
    omega

private def compileCycles (k : ℕ) (rows : Bits) : Bits :=
  let t := tape (expansion k) rows []
  afterFrame (afterFrame ((advance k)^[(bitEncode t).length + 1] t))

private theorem polyCompileCycles (k : ℕ) : IsPolyTime (compileCycles k) := by
  have hinit : IsPolyTime (fun rows => tape (expansion k) rows []) :=
    polyPack polyId (polyPack (polyBlocks _ _ _) (polyConst []))
  have hiter := (polyAdvance k).iterate 0 (fun x => by simpa using advance_length k x)
  exact ((hinit.comp hiter).comp polyAfterFrame).comp polyAfterFrame

private theorem compileCycles_spec (k c : ℕ) (es : List Arc) :
    compileCycles k (bitEncode (gad c es)) = bitEncode (cycles k c es) := by
  have hm : es.length ≤ (bitEncode (tape (expansion k) (bitEncode (gad c es)) [])).length + 1 := by
    rw [length_bitEncode_bits, tape_length]
    have := gad_length_le_code c es
    omega
  dsimp only [compileCycles]
  rw [iterate_cycles k c es [] _ hm]
  simp only [tape, afterFrame_delimit, List.nil_append]

private def convert (k : ℕ) (x : Bits) : Bits :=
  let g := convF x
  let n := decodeNat (firstFrame g)
  let es := firstFrame (afterFrame g)
  delimit (encodeNat (original k n)) ++ (bitEncode (palette k) ++ compileCycles k es)

private theorem polyConvert (k : ℕ) : IsPolyTime (convert k) := by
  have hn := isPolyTime_convF.comp polyFirstFrame
  have hes := (isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame
  have hlabel := polyEncodeAdd (polyConst (encodeNat k))
    (polyEncodeMul (polyConst (encodeNat 16)) hn)
  have hlabel' : IsPolyTime (fun x => encodeNat (original k (decodeNat (firstFrame (convF x))))) :=
    by simpa [original, Computability.decode_encodeNat, Function.comp_def] using hlabel
  exact polyPack hlabel' (polyAppend (polyConst (bitEncode (palette k)))
    (hes.comp (polyCompileCycles k)))

private theorem convert_spec (k n : ℕ) (es : List Arc) :
    convert k (encodeE n es) = bitEncode (instanceOf k n es) := by
  have pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
      bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  rw [convert, convF_encodeE, GraphColoring.Hardness.target]
  simp only [pair, BinaryNatEncoding.bitEncode_nat, firstFrame_delimit, afterFrame_delimit,
    decode_encodeNat, compileCycles_spec, instanceOf, encode_append]

/-- **SAT reduces to ORIENTED k-COLORING for every fixed `k ≥ 4`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Klostermeyer and MacGillivray (2004); Sopena (2016). -/
public theorem satDec_polyManyOneRed_orientedColoring (k : ℕ) (hk : 4 ≤ k) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (orientedColoringDec k) := by
  refine ⟨convert k ∘ reduceCol, isPolyTime_reduceCol.comp (polyConvert k), fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he, convert_spec]
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hb]
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  simp only [orientedColoringDec, bitDecode_bitEncode, decide_eq_true_eq, instanceOf_wellFormed hb,
    true_and, feasible_iff hk hb, and_iff_right hb']

end MetaMathlibExt.Complexity.NPComplete.OrientedColoring
