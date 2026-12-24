/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsDefs
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Four-port switches for EXACT COVER BY 3-SETS

Each triple has a backbone port and one port for each of its three entries. The fixed wiring
cycles through ports with the same label. Selecting a triple shifts its four connections by
one position, splicing the three element cycles into the backbone. The required number of
selected switches rules out overlaps.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Switch

open ExactCoverBy3Sets

/-- A triple index and a slot, with slot zero reserved for the backbone. -/
abbrev Port (c : List (List ℕ)) := Fin c.length × Fin 4

variable {c : List (List ℕ)}

/-- Label zero denotes the backbone. Positive labels are one more than the element. -/
def label (c : List (List ℕ)) (p : Port c) : ℕ :=
  if p.2 = 0 then 0 else (c.get p.1).getD (p.2.val - 1) 0 + 1

/-- Ports carrying `x`, in triple and then slot order. -/
def ports (c : List (List ℕ)) (x : ℕ) : List (Port c) :=
  (List.finRange c.length ×ˢ List.finRange 4).filter fun p => label c p == x

private theorem mem_ports {x : ℕ} {p : Port c} : p ∈ ports c x ↔ label c p = x := by
  obtain ⟨i, k⟩ := p
  simp [ports, List.mem_finRange]

private theorem nodup_ports (x : ℕ) : (ports c x).Nodup :=
  ((List.nodup_finRange _).product (List.nodup_finRange _)).filter _

/-- Each output is wired to the next input of the same label, wrapping around at the end. -/
def wire (c : List (List ℕ)) (p : Port c) : Port c := (ports c (label c p)).formPerm p

private theorem label_wire (p : Port c) : label c (wire c p) = label c p :=
  mem_ports.mp (List.formPerm_apply_mem_of_mem (mem_ports.mpr rfl))

/-- The wiring uses each input and each output exactly once. -/
theorem wire_bijective (c : List (List ℕ)) : Function.Bijective (wire c) := by
  apply Function.Injective.bijective_of_finite
  intro p q e
  have h : label c p = label c q := by rw [← label_wire p, e, label_wire]
  unfold wire at e
  rw [h] at e
  exact (ports c (label c q)).formPerm.injective e

/-- An unselected switch connects each input to its paired output. A selected switch connects
it to the preceding output in cyclic order. -/
def shift (s : Finset (Fin c.length)) (p : Port c) : Port c :=
  if p.1 ∈ s then (p.1, p.2 + 3) else p

/-- Regardless of the selected switches, every output has exactly one incoming connection. -/
theorem shift_bijective (s : Finset (Fin c.length)) :
    Function.Bijective (shift (c := c) s) := by
  apply Function.Injective.bijective_of_finite
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  have hi : i = j := by
    have := congrArg Prod.fst h
    simpa [shift, apply_ite Prod.fst] using this
  subst j
  by_cases hs : i ∈ s <;> simpa [shift, hs] using h

/-- The wiring and the switch connections form one circuit: any predicate on inputs that is
unchanged by following a switch and its outgoing wire is constant. -/
def Single (c : List (List ℕ)) (s : Finset (Fin c.length)) : Prop :=
  ∀ P : Port c → Prop, (∀ p, P (wire c (shift (c := c) s p)) ↔ P p) → ∀ p q, P p ↔ P q

private theorem same_label {x : ℕ} {p q : Port c} {P : Port c → Prop}
    (hp : label c p = x) (hq : label c q = x)
    (h : ∀ r, label c r = x → r ≠ q → (P (wire c r) ↔ P r)) : P p ↔ P q := by
  let f := (ports c x).formPerm
  obtain ⟨n, hn⟩ := ((nodup_ports (c := c) x).isCycleOn_formPerm.2
    (mem_ports.mpr hp) (mem_ports.mpr hq)).exists_nat_pow_eq
  change (f ^ n) p = q at hn
  induction n generalizing p with
  | zero =>
    have e : p = q := hn
    rw [e]
  | succ n ih =>
    by_cases e : p = q
    · rw [e]
    have he : wire c p = f p := by rw [wire, hp]
    apply (h p hp e).symm.trans
    apply ih (by rw [label_wire, hp])
    rw [he]
    rw [pow_succ] at hn
    exact hn

variable {q : ℕ} {s : Finset (Fin c.length)}

private def active (c : List (List ℕ)) (s : Finset (Fin c.length)) : Finset (Port c) :=
  s ×ˢ ({1, 2, 3} : Finset (Fin 4))

private theorem mem_active {p : Port c} : p ∈ active c s ↔ p.1 ∈ s ∧ p.2 ≠ 0 := by
  have h : ∀ k : Fin 4, k ∈ ({1, 2, 3} : Finset (Fin 4)) ↔ k ≠ 0 := by decide
  rw [active, Finset.mem_product, h]

private theorem card_active : (active c s).card = s.card * 3 := by
  rw [active, Finset.card_product]
  rfl

private theorem label_zero (p : Port c) : label c p = 0 ↔ p.2 = 0 := by
  simp [label]

private theorem label_mem (hw : WellFormed (q, c)) (p : Port c) (h : p.2 ≠ 0) :
    ∃ x ∈ c.get p.1, label c p = x + 1 := by
  have hl : (c.get p.1).length = 3 := (hw _ (c.get_mem p.1)).1
  have hi : p.2.val - 1 < (c.get p.1).length := by omega
  exact ⟨_, List.getElem_mem hi, by rw [label, ite_eq_right h, List.getD_eq_getElem _ _ hi]⟩

private theorem port_of_mem (hw : WellFormed (q, c)) {i : Fin c.length} {x : ℕ}
    (hx : x ∈ c.get i) : ∃ k : Fin 4, k ≠ 0 ∧ label c (i, k) = x + 1 := by
  have hl : (c.get i).length = 3 := (hw _ (c.get_mem i)).1
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  let k : Fin 4 := ⟨j + 1, by omega⟩
  have hk : k ≠ 0 := by simp [k, Fin.ext_iff]
  refine ⟨k, hk, ?_⟩
  simp only [label, ite_eq_right hk, k, Nat.add_sub_cancel, List.getD_eq_getElem _ _ hj]

private theorem label_inj (hw : WellFormed (q, c)) {p r : Port c}
    (hp : p.2 ≠ 0) (hr : r.2 ≠ 0) (hi : p.1 = r.1) (he : label c p = label c r) : p = r := by
  have ht := hw _ (c.get_mem r.1)
  have hl : (c.get r.1).length = 3 := ht.1
  have a : p.2.val - 1 < (c.get r.1).length := by omega
  have b : r.2.val - 1 < (c.get r.1).length := by omega
  rw [label, label, ite_eq_right hp, ite_eq_right hr, hi, List.getD_eq_getElem _ _ a,
    List.getD_eq_getElem _ _ b] at he
  have e := ht.2.1.getElem_inj_iff.mp (Nat.succ.inj he)
  exact Prod.ext hi (Fin.ext (by omega))

private def Exact (q : ℕ) (c : List (List ℕ)) (s : Finset (Fin c.length)) : Prop :=
  ∀ x < 3 * q, ∃! p : Port c, p ∈ active c s ∧ label c p = x + 1

private theorem choose (hw : WellFormed (q, c)) (hf : ExactCoverBy3SetsFeasible (q, c)) :
    ∃ s, Exact q c s := by
  obtain ⟨l, hl, hc⟩ := hf
  let s := Finset.univ.filter fun i : Fin c.length => c.get i ∈ l ∧ c.idxOf (c.get i) = i.val
  refine ⟨s, fun x hx => ?_⟩
  obtain ⟨a, ⟨ha, hxa⟩, hu⟩ := hc x hx
  let i : Fin c.length := ⟨c.idxOf a, List.idxOf_lt_length_of_mem (hl.subset ha)⟩
  have hi : c.get i = a := List.getElem_idxOf i.isLt
  obtain ⟨k, hk, he⟩ := port_of_mem hw (i := i) (hi.symm ▸ hxa)
  have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi]; exact ⟨ha, rfl⟩⟩
  refine ⟨(i, k), ⟨mem_active.mpr ⟨his, hk⟩, he⟩, ?_⟩
  rintro p ⟨hp, ep⟩
  obtain ⟨hs, hn⟩ := mem_active.mp hp
  obtain ⟨hm, hd⟩ := (Finset.mem_filter.mp hs).2
  obtain ⟨y, hy, ey⟩ := label_mem hw p hn
  have hya : y = x := Nat.succ.inj (ey.symm.trans ep)
  have e := hu (c.get p.1) ⟨hm, hya ▸ hy⟩
  rw [e] at hd
  exact label_inj hw hn hk (Fin.ext hd.symm) (ep.trans he.symm)

private theorem recover (hw : WellFormed (q, c)) (he : Exact q c s) :
    ExactCoverBy3SetsFeasible (q, c) := by
  let l := (List.finRange c.length).filter fun i => decide (i ∈ s)
  have hm (i : Fin c.length) : i ∈ l ↔ i ∈ s := by simp [l, List.mem_finRange]
  refine ⟨l.map c.get, ?_, fun x hx => ?_⟩
  · simpa only [List.map_get_finRange] using
      (show l.Sublist (List.finRange c.length) from List.filter_sublist).map c.get
  obtain ⟨p, ⟨hp, ep⟩, hu⟩ := he x hx
  obtain ⟨hs, hn⟩ := mem_active.mp hp
  obtain ⟨y, hy, ey⟩ := label_mem hw p hn
  have hxy : y = x := Nat.succ.inj (ey.symm.trans ep)
  refine ⟨c.get p.1, ⟨List.mem_map.mpr ⟨p.1, (hm _).mpr hs, rfl⟩, hxy ▸ hy⟩, ?_⟩
  rintro a ⟨ha, hxa⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  obtain ⟨k, hk, e⟩ := port_of_mem hw hxa
  have r := hu (i, k) ⟨mem_active.mpr ⟨(hm i).mp hi, hk⟩, e⟩
  exact congrArg c.get (congrArg Prod.fst r)

private theorem labels (hw : WellFormed (q, c))
    (h : ∀ x < 3 * q, ∃ p ∈ active c s, label c p = x + 1) :
    ((active c s).image (label c)).card = 3 * q := by
  have he : (active c s).image (label c) = (Finset.range (3 * q)).image Nat.succ := by
    ext y
    rw [Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨x, hx, e⟩ := label_mem hw p (mem_active.mp hp).2
      exact ⟨x, Finset.mem_range.mpr ((hw _ (c.get_mem p.1)).2.2 x hx), e.symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact h x (Finset.mem_range.mp hx)
  rw [he, Finset.card_image_of_injective _ Nat.succ_injective, Finset.card_range]

private theorem exact_card (hw : WellFormed (q, c)) (he : Exact q c s) : s.card = q := by
  have h := labels (s := s) hw fun x hx => (he x hx).exists
  have hi : Set.InjOn (label c) (active c s) := by
    intro p hp r hr e
    obtain ⟨x, hx, ex⟩ := label_mem hw p (mem_active.mp hp).2
    exact (he x ((hw _ (c.get_mem p.1)).2.2 x hx)).unique ⟨hp, ex⟩ ⟨hr, e.symm.trans ex⟩
  rw [Finset.card_image_of_injOn hi, card_active] at h
  omega

private theorem exact_single (hw : WellFormed (q, c)) (he : Exact q c s) : Single c s := by
  intro P h
  have off (p : Port c) (hp : p.1 ∉ s) : P (wire c p) ↔ P p := by
    simpa only [shift, ite_eq_right hp] using h p
  have const (p : Port c) (hp : p.2 ≠ 0) :
      ∃ r ∈ active c s, ∀ u, label c u = label c p → (P u ↔ P r) := by
    obtain ⟨x, hx, ex⟩ := label_mem hw p hp
    obtain ⟨r, ⟨hr, er⟩, hu⟩ := he x ((hw _ (c.get_mem p.1)).2.2 x hx)
    refine ⟨r, hr, fun u eu => same_label (eu.trans ex) er ?_⟩
    intro v hv hne
    apply off
    intro hs
    have hn : v.2 ≠ 0 := fun hz => by
      have := (label_zero v).mpr hz
      omega
    exact hne (hu v ⟨mem_active.mpr ⟨hs, hn⟩, hv⟩)
  have link (i : Fin c.length) (k : Fin 4) (hk : k ≠ 0) :
      P (wire c (i, k)) ↔ P (i, k) := by
    obtain ⟨r, _, hr⟩ := const (i, k) hk
    exact (hr _ (label_wire _)).trans (hr _ rfl).symm
  have on (i : Fin c.length) (hi : i ∈ s) :
      (P (wire c (i, 0)) ↔ P (i, 0)) ∧ ∀ k, P (i, k) ↔ P (i, 0) := by
    have step (k : Fin 4) : P (wire c (i, k + 3)) ↔ P (i, k) := by
      simpa only [shift, ite_eq_left hi] using h (i, k)
    have h3 : P (i, 3) ↔ P (i, 0) := (link i 3 (by decide)).symm.trans (step 0)
    have h2 : P (i, 2) ↔ P (i, 0) := ((link i 2 (by decide)).symm.trans (step 3)).trans h3
    have h1 : P (i, 1) ↔ P (i, 0) := ((link i 1 (by decide)).symm.trans (step 2)).trans h2
    refine ⟨(step 1).trans h1, fun k => ?_⟩
    fin_cases k
    · exact Iff.rfl
    · exact h1
    · exact h2
    · exact h3
  have base (i j : Fin c.length) : P (i, 0) ↔ P (j, 0) := by
    refine same_label ((label_zero _).mpr rfl) ((label_zero _).mpr rfl) ?_
    rintro ⟨a, k⟩ ha _
    have hk : k = 0 := (label_zero _).mp ha
    subst k
    by_cases hmem : a ∈ s
    · exact (on a hmem).1
    · exact off _ hmem
  have all (p : Port c) : P p ↔ P (p.1, 0) := by
    by_cases hp : p.2 = 0
    · rw [← hp]
    obtain ⟨r, hr, hu⟩ := const p hp
    exact (hu p rfl).trans (((on r.1 (mem_active.mp hr).1).2 r.2).trans (base _ _))
  exact fun p r => (all p).trans ((base _ _).trans (all r).symm)

private theorem single_exact (hw : WellFormed (q, c)) (hs : Single c s) (hn : s.card ≤ q)
    (hc : ∀ x < 3 * q, ∃ a ∈ c, x ∈ a) : Exact q c s := by
  have hits (x : ℕ) (hx : x < 3 * q) : ∃ p ∈ active c s, label c p = x + 1 := by
    obtain ⟨a, ha, hxa⟩ := hc x hx
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    obtain ⟨k, _, ek⟩ := port_of_mem hw hxa
    by_contra hnone
    have miss (p : Port c) (hp : p.1 ∈ s) : label c p ≠ x + 1 := by
      intro e
      apply hnone
      exact ⟨p, mem_active.mpr ⟨hp, fun hz => by have := (label_zero p).mpr hz; omega⟩, e⟩
    have h : ∀ p, label c (wire c (shift (c := c) s p)) = x + 1 ↔ label c p = x + 1 := by
      intro p
      rw [label_wire]
      by_cases hp : p.1 ∈ s
      · rw [shift, ite_eq_left hp]
        exact iff_of_false (miss _ hp) (miss p hp)
      · rw [shift, ite_eq_right hp]
    have e := (hs (fun p => label c p = x + 1) h (i, k) (i, 0)).mp ek
    have h0 := (label_zero (c := c) (i, 0)).mpr rfl
    omega
  have inj : Set.InjOn (label c) (active c s) := by
    apply Finset.card_image_iff.mp
    apply le_antisymm Finset.card_image_le
    rw [labels hw hits, card_active]
    omega
  intro x hx
  obtain ⟨p, hp, e⟩ := hits x hx
  exact ⟨p, ⟨hp, e⟩, fun r hr => inj hr.1 hp (hr.2.trans e.symm)⟩

/-- In a well-formed family where all elements occur, a single circuit using at most `q`
selected switches needs exactly `q` of them. -/
theorem Single.card_eq (hs : Single c s) (hw : WellFormed (q, c))
    (hc : ∀ x < 3 * q, ∃ a ∈ c, x ∈ a) (hn : s.card ≤ q) : s.card = q :=
  exact_card hw (single_exact hw hs hn hc)

/-- A well-formed family of triples has an exact cover if and only if every element occurs
and selecting at most `q` switches can produce a single circuit. This includes families with
repeated triples, which the definition of exact cover distinguishes only by value. -/
theorem feasible_iff (hw : WellFormed (q, c)) :
    ExactCoverBy3SetsFeasible (q, c) ↔
      (∀ x < 3 * q, ∃ a ∈ c, x ∈ a) ∧ ∃ s : Finset (Fin c.length), s.card ≤ q ∧ Single c s := by
  constructor
  · intro hf
    obtain ⟨s, he⟩ := choose hw hf
    refine ⟨?_, s, (exact_card hw he).le, exact_single hw he⟩
    obtain ⟨l, hl, hc⟩ := hf
    intro x hx
    obtain ⟨a, ⟨ha, hxa⟩, _⟩ := hc x hx
    exact ⟨a, hl.subset ha, hxa⟩
  · rintro ⟨hc, s, hn, hs⟩
    exact recover hw (single_exact hw hs hn hc)

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Switch
