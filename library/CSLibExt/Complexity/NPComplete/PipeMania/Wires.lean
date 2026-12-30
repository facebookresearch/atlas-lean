/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PipeMania.Switches
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.NPComplete.PipeManiaMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# Computing the wires of the PIPE MANIA switches

The circuit uses finite indices. To compute its wires on bit strings, list the indices as
pairs of natural numbers, find the index of a port in its label class, and advance by one
modulo the size of the class. No loop is bounded by an element label.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Switch

open Cslib.Complexity.PolynomialEncoding

variable {c : List (List ℕ)}

/-- The pair of natural numbers encoding a port. -/
def address (p : Port c) : ℕ × ℕ := (p.1.val, p.2.val)

/-- All output ports in the order used to assign the wires their levels. -/
def outputs (c : List (List ℕ)) : List (Port c) := List.finRange c.length ×ˢ List.finRange 4

/-- Pairs of addresses of an output port and its wired input port. -/
def wiring (c : List (List ℕ)) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (outputs c).map fun p => (address (c := c) p, address (c := c) (wire c p))

private abbrev Pair := ℕ × ℕ
private abbrev Family := List (List ℕ)

private def rawPorts (c : Family) : List Pair :=
  (List.range c.length).flatMap fun i => (List.range 4).map fun k => (i, k)

private def rawLabel (c : Family) (p : Pair) : ℕ :=
  if p.2 = 0 then 0 else (c.getD p.1 []).getD (p.2 - 1) 0 + 1

private def index (l : List Pair) (p : Pair) : ℕ :=
  ((l.zipIdx.filter fun z => z.1 == p).getD 0 ((0, 0), 0)).2

private def next (c : Family) (p : Pair) : Pair :=
  let l := (rawPorts c).filter fun v => rawLabel c v == rawLabel c p
  l.getD ((index l p + 1) % l.length) (0, 0)

private theorem rawPorts_eq (c : Family) : rawPorts c = (outputs c).map (address (c := c)) := by
  rw [rawPorts, ← List.map_coe_finRange_eq_range, ← List.map_coe_finRange_eq_range]
  change _ = ((List.finRange c.length).flatMap fun i =>
    (List.finRange 4).map (Prod.mk i)).map (address (c := c))
  simp only [List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def, address]

private theorem rawLabel_address (p : Port c) : rawLabel c (address (c := c) p) = label c p := by
  simp [rawLabel, label, address, List.get_eq_getElem]

private theorem index_unique {l : List Pair} {p : Pair} (hl : l.Nodup) {j : ℕ}
    (hj : j < l.length) (e : l[j] = p) : index l p = j := by
  let v := l.zipIdx.filter fun z => z.1 == p
  have hm : (p, j) ∈ v := List.mem_filter.mpr
    ⟨List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hj, e]), by simp⟩
  have hv : 0 < v.length := List.length_pos_of_mem hm
  have hfirst := List.getElem_mem hv
  obtain ⟨hz, he⟩ := List.mem_filter.mp hfirst
  have h := List.mem_zipIdx_iff_getElem?.mp hz
  obtain ⟨hi, ea⟩ := List.getElem?_eq_some_iff.mp h
  have eq := hl.getElem_inj_iff.mp (ea.trans ((beq_iff_eq.mp he).trans e.symm))
  change (v.getD 0 _).2 = j
  rw [List.getD_eq_getElem _ _ hv]
  exact eq

private theorem next_eq (p : Port c) :
    next c (address (c := c) p) = address (c := c) (wire c p) := by
  let a := address (c := c)
  let l := ports c (label c p)
  have eq : (rawPorts c).filter (fun v => rawLabel c v == rawLabel c (a p)) = l.map a := by
    rw [rawPorts_eq, List.filter_map]
    simp only [l, a, Function.comp_def, rawLabel_address, ports, outputs]
  have hn : l.Nodup :=
    ((List.nodup_finRange _).product (List.nodup_finRange _)).filter _
  have hm : p ∈ l := by
    obtain ⟨i, k⟩ := p
    simp [l, ports, List.mem_finRange]
  have ha : Function.Injective a := by
    intro x y e
    exact Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e))
  obtain ⟨j, hj, h⟩ := List.mem_iff_getElem.mp hm
  have hj' : j < (l.map a).length := by simpa using hj
  have e : (l.map a)[j] = a p := by rw [List.getElem_map, h]
  have ht : (j + 1) % l.length < (l.map a).length := by
    rw [List.length_map]
    exact Nat.mod_lt _ (by omega)
  have ht' : (j + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  have hw : wire c p = l[(j + 1) % l.length] := by
    change l.formPerm p = _
    exact (congrArg l.formPerm h.symm).trans (List.formPerm_apply_getElem _ hn _ hj)
  dsimp only [next]
  rw [eq, index_unique (hn.map ha) hj' e, List.length_map, hw,
    List.getD_eq_getElem _ _ ht, List.getElem_map]

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem filter {l : α → List β} {f : α → β → Bool} (hl : PolyRaw l)
    (hf : PolyRaw fun p : α × β => f p.1 p.2) : PolyRaw fun a => (l a).filter (f a) := by
  apply (hl.listFlatMap (f := fun a b => if f a b then [b] else [])
    (hf.ite PolyRaw.snd.singleton .nil)).congr
  intro a
  induction l a with
  | nil => rfl
  | cons b t ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    cases f a b <;> simp

private theorem raw_ports : PolyRaw rawPorts := by
  unfold rawPorts
  refine PolyRaw.listFlatMap PolyRaw.rangeLength ?_
  exact PolyRaw.listMap (.const (List.range 4)) ((PolyRaw.fst.comp .snd).pair .snd)

private theorem raw_label {c : α → Family} {p : α → Pair} (hc : PolyRaw c) (hp : PolyRaw p) :
    PolyRaw fun a => rawLabel (c a) (p a) := by
  have k := hp.comp .snd
  have l := polyRaw_getD hc (hp.comp .fst) []
  have x := polyRaw_getD l (k.natSub (.const 1)) 0
  apply (((k.pair (.const 0)).comp .natEq).ite (.const 0) (x.natAdd (.const 1))).congr
  intro a
  simp [rawLabel]

private theorem raw_index {l : α → List Pair} {p : α → Pair} (hl : PolyRaw l) (hp : PolyRaw p) :
    PolyRaw fun a => index (l a) (p a) := by
  have same : PolyRaw fun z : α × (Pair × ℕ) => z.2.1 == p z.1 := by
    have x := PolyRaw.snd_fst (β := α) (γ := Pair) (δ := ℕ)
    have y := (PolyRaw.fst (β := Pair × ℕ)).comp hp
    apply (PolyRaw.boolOp Bool.and (((x.comp .fst).pair (y.comp .fst)).comp .natEq)
      (((x.comp .snd).pair (y.comp .snd)).comp .natEq)).congr
    intro a
    rw [Bool.eq_iff_iff]
    simp [Prod.ext_iff]
  have h := filter (f := fun a z => z.1 == p a) (hl.comp .zipIdx) same
  exact (polyRaw_getD h (.const 0) ((0, 0), 0)).comp .snd

private theorem raw_next {c : α → Family} {p : α → Pair} (hc : PolyRaw c) (hp : PolyRaw p) :
    PolyRaw fun a => next (c a) (p a) := by
  have test : PolyRaw (fun z : α × Pair => rawLabel (c z.1) z.2 == rawLabel (c z.1) (p z.1)) := by
    have t := (PolyRaw.fst (β := Pair)).comp hc
    apply (((raw_label t .snd).pair (raw_label t (PolyRaw.fst.comp hp))).comp .natEq).congr
    intro z
    rw [Bool.eq_iff_iff]
    simp
  have l := filter (f := fun a v => rawLabel (c a) v == rawLabel (c a) (p a))
    (hc.comp raw_ports) test
  have k := ((raw_index l hp).natAdd (.const 1)).pair (l.comp .length)
  have md : PolyRaw (fun p : Pair => p.1 % p.2) := BinaryNatArith.natMod_raw
  exact polyRaw_getD l (k.comp md) (0, 0)

/-- Generating the fixed wiring is raw polynomial-time on the list of triples. -/
theorem polyRaw_wiring : PolyRaw wiring := by
  apply (raw_ports.listMap (f := fun c p => (p, next c p))
    (PolyRaw.snd.pair (raw_next .fst .snd))).congr
  intro c
  simp only [rawPorts_eq, List.map_map, Function.comp_def, next_eq, wiring]

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Switch
