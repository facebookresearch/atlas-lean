/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.SuccinctThreeSATDefs
import CSLibExt.Computability.Complexity.ACGateBridge

/-!
# Gate by gate evaluation of succinct 3SAT descriptors

Well-formedness of a descriptor gate by gate (`GateOk`, `s3WellFormed_iff`), the value of a gate as
its Boolean operation on the values of the gates it refers to (`gateVal_eq`), the bits of the
inputs and of the outputs, and descriptors given as concatenations of layers of gates (`layer`,
`At`).
-/

public section

namespace MetaMathlibExt.Complexity.KeyTheorems.SuccinctThreeSATNEXPComplete.Internal

open Cslib.Complexity.Classes

/-! ### Well-formed descriptors -/

-- The gate may stand at index `b`: it has the shape of its kind and refers only to gates before
-- `b`, or to an input below `n + 2`.
@[expose] def GateOk (n b : ℕ) : S3Gate → Prop
  | (0, [i]) => i < n + 2
  | (1, [k]) => k ≤ 1
  | (2, [a]) => a < b
  | (3, l) => ∀ a ∈ l, a < b
  | (4, l) => ∀ a ∈ l, a < b
  | _ => False

private theorem GateOk.mono {n b b' : ℕ} (h : b ≤ b') : ∀ {g : S3Gate}, GateOk n b g → GateOk n b' g
  | (0, [_]), hg => hg
  | (1, [_]), hg => hg
  | (2, [_]), hg => lt_of_lt_of_le hg h
  | (3, _), hg => fun a ha => (hg a ha).trans_le h
  | (4, _), hg => fun a ha => (hg a ha).trans_le h

-- The gates of `C` may stand at the indices from `b` on.
@[expose] def OkFrom (n b : ℕ) (C : List S3Gate) : Prop :=
  ∀ j g, C[j]? = some g → GateOk n (b + j) g

theorem okFrom_nil (n b : ℕ) : OkFrom n b [] := by
  intro j g h
  simp at h

private theorem OkFrom.append {n b : ℕ} {A C : List S3Gate} (hA : ∀ g ∈ A, GateOk n b g)
    (hC : OkFrom n (b + A.length) C) : OkFrom n b (A ++ C) := by
  intro j g h
  by_cases hj : j < A.length
  · rw [List.getElem?_append_left hj] at h
    exact (hA g (List.mem_of_getElem? h)).mono (Nat.le_add_right _ _)
  · rw [List.getElem?_append_right (by omega)] at h
    have := hC _ g h
    rwa [show b + A.length + (j - A.length) = b + j by omega] at this

private theorem validGate_iff (C : List S3Gate) (n j : ℕ) :
    s3ValidGate C n j ↔ ∃ g, C[j]? = some g ∧ GateOk n j g := by
  unfold s3ValidGate
  constructor
  · intro h
    split at h
    all_goals first | exact h.elim | (rename_i heq; exact ⟨_, heq, h⟩)
  · rintro ⟨g, hg, h⟩
    rw [hg]
    unfold GateOk at h
    split at h <;> first | exact h | exact h.elim

private theorem gateInputs_lt {n b : ℕ} : ∀ {g : S3Gate}, GateOk n b g →
    ∀ a ∈ gateInputs (acGateOfPair (n := n + 2) g), a < b
  | (0, [i]), h, a, ha => by
    have hi : i < n + 2 := h
    simp [acGateOfPair, hi, gateInputs] at ha
  | (1, [_]), _, a, ha => by simp [acGateOfPair, gateInputs] at ha
  | (2, [i]), h, a, ha => by
    simp only [acGateOfPair, gateInputs, List.mem_singleton] at ha
    exact ha ▸ h
  | (3, _), h, a, ha => h a ha
  | (4, _), h, a, ha => h a ha

theorem s3WellFormed_iff {C : List S3Gate} {n : ℕ} :
    s3WellFormed C n ↔ n + 1 ≤ C.length ∧ OkFrom n 0 C := by
  constructor
  · rintro ⟨hl, hv, -⟩
    refine ⟨hl, fun j g hg => ?_⟩
    obtain ⟨g', hg', h⟩ := (validGate_iff C n j).mp
      (hv j (List.getElem?_eq_some_iff.mp hg).1)
    rw [hg] at hg'
    rw [Nat.zero_add, Option.some.inj hg']
    exact h
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun j hj => (validGate_iff C n j).mpr ⟨C[j], List.getElem?_eq_getElem hj, ?_⟩,
      fun j hj a ha => ?_⟩
    · simpa using h j _ (List.getElem?_eq_getElem hj)
    · have hj' : j < C.length := by simpa using hj
      rw [List.getElem_map] at ha
      exact gateInputs_lt (by simpa using h j _ (List.getElem?_eq_getElem hj')) a ha

/-! ### Values of gates -/

-- The value of gate `i` of `C` on the inputs `α`, false past the last gate.
@[expose] def gateVal (C : List S3Gate) (α : List Bool) (n i : ℕ) : Bool :=
  (s3CircuitEval C α n).getD i false

-- The value of a gate, given the inputs `a` and the values `v` of the gates before it.
@[expose] def gateSem (a v : ℕ → Bool) : S3Gate → Bool
  | (0, [i]) => a i
  | (1, [k]) => decide (k = 1)
  | (2, [i]) => !v i
  | (3, l) => l.all v
  | (4, l) => l.any v
  | _ => false

private theorem circuitEval_take {n : ℕ} (D : List (ACGate n)) (x : Fin n → Bool) (j : ℕ) :
    circuitEval (D.take j) x = (circuitEval D x).take j := by
  induction D using List.reverseRecOn generalizing j with
  | nil => simp [circuitEval]
  | append_singleton D g ih =>
    rw [circuitEval_append_singleton]
    by_cases hj : j ≤ D.length
    · rw [List.take_append_of_le_length hj, ih, List.take_append_of_le_length (by simpa using hj)]
    · rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega),
        circuitEval_append_singleton]

theorem length_s3CircuitEval (C : List S3Gate) (α : List Bool) (n : ℕ) :
    (s3CircuitEval C α n).length = C.length := by
  simp [s3CircuitEval]

private theorem getD_take {vs : List Bool} {j a : ℕ} (h : a < j) :
    (vs.take j).getD a false = vs.getD a false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]

-- `List.all` and `List.any` depend only on the values of the test on the list.
private theorem all_congr_mem {l : List ℕ} {f g : ℕ → Bool} (h : ∀ a ∈ l, f a = g a) :
    l.all f = l.all g := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact ⟨fun hf a ha => h a ha ▸ hf a ha, fun hg a ha => (h a ha).symm ▸ hg a ha⟩

private theorem any_congr_mem {l : List ℕ} {f g : ℕ → Bool} (h : ∀ a ∈ l, f a = g a) :
    l.any f = l.any g := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  exact ⟨fun ⟨a, ha, hf⟩ => ⟨a, ha, h a ha ▸ hf⟩, fun ⟨a, ha, hg⟩ => ⟨a, ha, (h a ha).symm ▸ hg⟩⟩

private theorem gateValue_eq {n j : ℕ} (α vs : List Bool) : ∀ {g : S3Gate}, GateOk n j g →
    gateValue (vs.take j) (fun i : Fin (n + 2) => α.getD i.val false) (acGateOfPair g) =
      gateSem (fun i => α.getD i false) (fun i => vs.getD i false) g
  | (0, [i]), h => by
    have hi : i < n + 2 := h
    simp [acGateOfPair, hi, gateValue, gateSem]
  | (1, [k]), _ => rfl
  | (2, [i]), h => by
    change (!((vs.take j).getD i false)) = !(vs.getD i false)
    rw [getD_take h]
  | (3, l), h => all_congr_mem fun a ha => getD_take (h a ha)
  | (4, l), h => any_congr_mem fun a ha => getD_take (h a ha)

-- Adding a gate adds its value to the list of values.
theorem s3CircuitEval_concat {C : List S3Gate} {n : ℕ} {g : S3Gate} (hg : GateOk n C.length g)
    (α : List Bool) : s3CircuitEval (C ++ [g]) α n = s3CircuitEval C α n ++
      [gateSem (fun i => α.getD i false) (fun i => (s3CircuitEval C α n).getD i false) g] := by
  have h := gateValue_eq α (s3CircuitEval C α n) hg
  rw [List.take_of_length_le (length_s3CircuitEval C α n).le] at h
  rw [← h, s3CircuitEval, List.map_append, List.map_singleton, circuitEval_append_singleton]
  rfl

-- In a well-formed descriptor each gate has the value of its operation on the values of the
-- gates it refers to.
theorem gateVal_eq {C : List S3Gate} {n : ℕ} (hC : OkFrom n 0 C) (α : List Bool) {j : ℕ}
    {g : S3Gate} (hj : C[j]? = some g) :
    gateVal C α n j = gateSem (fun i => α.getD i false) (gateVal C α n) g := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  have hok : GateOk n j C[j] := by simpa using hC j _ hj
  rw [show gateVal C α n = fun i => (s3CircuitEval C α n).getD i false from rfl,
    ← gateValue_eq α (s3CircuitEval C α n) hok]
  set D := C.map (acGateOfPair (n := n + 2)) with hD
  set x : Fin (n + 2) → Bool := fun i => α.getD i.val false with hx
  have hlt' : j < D.length := by simpa [hD] using hlt
  have h := circuitEval_take D x (j + 1)
  rw [List.take_add_one, List.getElem?_eq_getElem hlt', Option.toList_some,
    circuitEval_append_singleton, circuitEval_take] at h
  have hl : ((circuitEval D x).take j).length = j := by simp; omega
  have h' := congrArg (fun l : List Bool => l.getD j false) h
  rw [List.getD_append_right _ _ _ _ hl.le, hl, Nat.sub_self, getD_take (Nat.lt_succ_self j)] at h'
  change (circuitEval D x).getD j false = _
  rw [← h', show D[j] = acGateOfPair C[j] by simp [hD]]
  rfl

/-! ### Bits -/

theorem getD_s3BitsOf (i n r : ℕ) :
    (s3BitsOf i n).getD r false = (decide (r < n) && i.testBit r) := by
  rw [List.getD_eq_getElem?_getD, s3BitsOf, List.getElem?_map]
  by_cases h : r < n
  · rw [List.getElem?_range h]
    simp [h, Nat.testBit_eq_decide_div_mod_eq]
  · rw [List.getElem?_eq_none (by simpa using h)]
    simp [h]

theorem testBit_s3BitsToNum (l : List Bool) (k : ℕ) :
    (s3BitsToNum l).testBit k = l.getD k false := by
  induction l generalizing k with
  | nil => simp [s3BitsToNum]
  | cons b l ih =>
    have hb : s3BitsToNum (b :: l) = Nat.bit b (s3BitsToNum l) := by
      rw [s3BitsToNum, Nat.bit_val]
      cases b
      · simp
      · simp [Nat.add_comm]
    rw [hb]
    cases k with
    | zero => rw [Nat.testBit_bit_zero]; rfl
    | succ k => rw [Nat.testBit_bit_succ, ih]; rfl

/-! ### Layers -/

-- The gates `g 0, …, g (ℓ - 1)`.
@[expose] def layer (ℓ : ℕ) (g : ℕ → S3Gate) : List S3Gate := (List.range ℓ).map g

@[simp] theorem length_layer (ℓ : ℕ) (g : ℕ → S3Gate) : (layer ℓ g).length = ℓ := by simp [layer]

-- The gates `g 0, …, g (ℓ - 1)` stand in `C` from index `b` on.
@[expose] def At (C : List S3Gate) (b ℓ : ℕ) (g : ℕ → S3Gate) : Prop :=
  ∀ i < ℓ, C[b + i]? = some (g i)

private theorem at_layer (ℓ : ℕ) (g : ℕ → S3Gate) (C : List S3Gate) :
    At (layer ℓ g ++ C) 0 ℓ g := by
  intro i hi
  rw [Nat.zero_add, List.getElem?_append_left (by simpa using hi)]
  simp [layer, hi]

private theorem At.append {A C : List S3Gate} {b b' ℓ : ℕ} {g : ℕ → S3Gate} (h : At C b ℓ g)
    (hb : A.length + b = b') : At (A ++ C) b' ℓ g := by
  intro i hi
  rw [List.getElem?_append_right (by omega), show b' + i - A.length = b + i by omega]
  exact h i hi

-- The concatenation of the layers with the lengths and gates listed in `L`.
@[expose] def ofLayers (L : List (ℕ × (ℕ → S3Gate))) : List S3Gate :=
  L.flatMap fun l => layer l.1 l.2

-- The number of gates in the first `i` layers.
@[expose] def offset (L : List (ℕ × (ℕ → S3Gate))) (i : ℕ) : ℕ := ((L.take i).map Prod.fst).sum

theorem length_ofLayers (L : List (ℕ × (ℕ → S3Gate))) :
    (ofLayers L).length = offset L L.length := by
  simp [ofLayers, offset, List.length_flatMap]

theorem at_ofLayers {L : List (ℕ × (ℕ → S3Gate))} {i ℓ : ℕ} {g : ℕ → S3Gate}
    (h : L[i]? = some (ℓ, g)) : At (ofLayers L) (offset L i) ℓ g := by
  induction L generalizing i with
  | nil => simp at h
  | cons l L ih =>
    cases i with
    | zero =>
      obtain rfl := Option.some.inj h
      exact at_layer _ _ _
    | succ i => exact .append (ih h) (by simp [offset])

theorem OkFrom.layer {n b ℓ : ℕ} {g : ℕ → S3Gate} {C : List S3Gate}
    (hg : ∀ i < ℓ, GateOk n b (g i)) (hC : OkFrom n (b + ℓ) C) : OkFrom n b (layer ℓ g ++ C) := by
  refine OkFrom.append (fun a ha => ?_) (by simpa using hC)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  exact hg i (List.mem_range.mp hi)

-- The value of a gate of a layer.
theorem At.val {C : List S3Gate} {n b ℓ : ℕ} {g : ℕ → S3Gate} (h : At C b ℓ g)
    (hC : OkFrom n 0 C) (α : List Bool) {i : ℕ} (hi : i < ℓ) :
    gateVal C α n (b + i) = gateSem (fun i => α.getD i false) (gateVal C α n) (g i) :=
  gateVal_eq hC α (h i hi)

end MetaMathlibExt.Complexity.KeyTheorems.SuccinctThreeSATNEXPComplete.Internal
