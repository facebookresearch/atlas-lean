/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Signals

/-!
# Evaluating the labeled junctions

Read each signed literal by complementing its named signal when its sign
is negative. The only new names needed in a layer are the four internal
signals of a NAND. Their exact-one constraints are the three equations
read off at the corresponding junctions. Eliminating the new names
recovers the ordered relation on the two rims.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Crossing

/-- The top rim has the uncomplemented input names in order. -/
def inputs (k : ℕ) : List Literal := (List.range k).map fun j => (j, false)

/-- An exact-one constraint on three signed names. -/
def Test (v : ℕ → Bool) : List Literal → Prop
  | [x, y, z] => Logic.One (value v x) (value v y) (value v z)
  | _ => False

/-- Interpret the signed seam lists and the ternary equations of one drawing. -/
def Assign (k : ℕ) (op : Option Logic.Op) (u v : List Bool) : Prop :=
  ∃ f : ℕ → Bool, u = (inputs k).map (value f) ∧ v = (outputs k op).map (value f) ∧
    ∀ g ∈ equations k op, Test f g.2

private theorem eval_inputs (k : ℕ) (f : ℕ → Bool) :
    (inputs k).map (value f) = (List.range k).map f := by
  simp [inputs, value, Function.comp_def]

private theorem read_input {k : ℕ} {f : ℕ → Bool} {u : List Bool}
    (h : u = (inputs k).map (value f)) (j : ℕ) (hj : j < k) : u.getD j false = f j := by
  rw [h, eval_inputs, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    List.getElem_range]

/-- The four internal variables may be chosen independently of the input list. -/
private theorem extend {k : ℕ} (u : List Bool) (hu : u.length = k) (a b c t : Bool) :
    ∃ f : ℕ → Bool, u = (inputs k).map (value f) ∧ f k = a ∧ f (k + 1) = b ∧
      f (k + 2) = c ∧ f (k + 3) = t := by
  let f (j : ℕ) := if j < k then u.getD j false else
    if j = k then a else if j = k + 1 then b else if j = k + 2 then c else t
  refine ⟨f, ?_, by simp [f]⟩
  rw [eval_inputs]
  apply List.ext_getElem (by simp [hu])
  intro j hj _
  rw [List.getElem_map, List.getElem_range]
  simp only [f, ite_eq_left (show j < k by omega), List.getD_eq_getElem _ _ hj]

/-- Eliminating the signed names of a legal layer leaves precisely its seam relation. -/
theorem assign_iff {k : ℕ} {op : Option Logic.Op} (h : legal k op) (u v : List Bool) :
    Assign k op u v ↔ Stage (k, op) u v := by
  have eqDup (f : ℕ → Bool) (hu : u = (inputs k).map (value f)) (j) (hj : j < k) :
      (outputs k (some (.dup j))).map (value f) = u.take j ++ u.getD j false :: u.drop j := by
    rw [read_input hu j hj, hu]
    simp only [outputs, inputs, List.map_append, List.map_cons, List.map_take,
      List.map_drop, value, Bool.xor_false]
  have eqNand (f : ℕ → Bool) (hu : u = (inputs k).map (value f)) (j) :
      (outputs k (some (.nand j))).map (value f) = u.take j ++ (!f k) :: u.drop (j + 2) := by
    rw [hu]
    simp only [outputs, inputs, List.map_append, List.map_cons, List.map_take,
      List.map_drop, value, Bool.xor_true]
  constructor
  · rintro ⟨f, top, bot, ok⟩
    refine ⟨by simp [top, inputs], h, ?_⟩
    rcases op with _ | ⟨j⟩ | ⟨j⟩
    · exact bot.trans top.symm
    · simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at h
      exact bot.trans (eqDup f top j h.1)
    · simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [equations, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_true, Test, value, Bool.xor_false, Bool.xor_true] at ok
      refine ⟨f k, f (k + 1), f (k + 2), f (k + 3), ?_⟩
      rw [read_input top j (by omega), read_input top (j + 1) h.1]
      exact ⟨ok.1, ok.2.1, ok.2.2, bot.trans (eqNand f top j)⟩
  rintro ⟨hu, -, data⟩
  rcases op with _ | ⟨j⟩ | ⟨j⟩
  · obtain ⟨f, hf, -⟩ := extend u hu false false false false
    exact ⟨f, hf, Eq.trans data hf, by simp [equations]⟩
  · obtain ⟨f, hf, -⟩ := extend u hu false false false false
    simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨f, hf, Eq.trans data (eqDup f hf j h.1).symm, by simp [equations]⟩
  · change ∃ a b c t : Bool, Logic.One (!(u.getD j false)) a b ∧ Logic.One t b c ∧
      Logic.One (!(u.getD (j + 1) false)) c a ∧ v = u.take j ++ (!a) :: u.drop (j + 2) at data
    obtain ⟨a, b, c, t, e₁, e₂, e₃, bot⟩ := data
    obtain ⟨f, hf, fa, fb, fc, ft⟩ := extend u hu a b c t
    simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [read_input hf j (by omega)] at e₁
    rw [read_input hf (j + 1) h.1] at e₃
    refine ⟨f, hf, by rw [eqNand f hf, fa, bot], ?_⟩
    simp [equations, Test, value, fa, fb, fc, ft, e₁, e₂, e₃]

/-- The labels encountered at a node in the order of the drawn runs. -/
def readings (cs : List Cable) (a : Coloring) (p : Point) :=
  ((cs.flatMap Cable.ends).filter fun t => t.1 == p).map fun t => a p t.2.1

/-- At every junction of a layer, a geometrically consistent coloring
reads as a single valuation of that layer's signed labels. -/
theorem readings_factor {k : ℕ} {op : Option Logic.Op} (h : legal k op) {a : Coloring}
    (ha : Agrees ((equations k op).map Prod.fst) (cables k op) a) :
    ∃ f, ∀ p, readings (cables k op) a p = (touches (cables k op) p).map (value f) := by
  obtain ⟨f, hf⟩ := factor h ha
  refine ⟨f, fun p => ?_⟩
  rw [readings, touches, List.map_map]
  apply List.map_congr_left
  intro x hx
  obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp h₂]
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp h₁
  simp only [Cable.ends, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact hf c hc false
  · exact hf c hc true

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Crossing
