/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TrainingThreeNodeNeuralNetworkDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Algebra.BigOperators.Fin

/-!
# SAT reduces to TRAINING A 3-NODE NEURAL NETWORK

The reduction goes through GRAPH COLORING. Its first step, from
`CSLibExt.Complexity.NPComplete.GraphColoring.Hardness`, turns every bit string, malformed ones
included, into a well-formed instance with three colors. Its second step, `fromGraph`, turns such
an instance into a training set that some network fits exactly when the graph is 3-colorable.

The training set follows the reduction from SET SPLITTING in the source (not read; unverified).
The proofs are derived here.

Source:
A. L. Blum and R. L. Rivest, "Training a 3-node neural network is NP-complete", Neural Networks
5(1) (1992), 117-127, doi:10.1016/S0893-6080(05)80010-3; conference version in *Advances in
Neural Information Processing Systems 1* (NIPS 1988), 494-501 (problem TRAINING A 3-NODE NEURAL
NETWORK and its Theorem).
-/

namespace MetaMathlibExt.Complexity.NPComplete.TrainingThreeNodeNeuralNetwork

open Cslib.MachineLearning.Perceptron (sign)
open Cslib.Complexity.Karp (ColProper)

/-! ### Nodes on examples with labeled inputs -/

-- The inputs carry labels, and an example is given by the labels at which it is `1`.
private abbrev Label := ℕ × ℕ

-- The example given by `S`, where `K` lists the labels of the inputs, possibly with repetitions.
private def row (K S : List Label) : List Bool := K.map fun i => decide (i ∈ S)

-- The total weight of the inputs with label `i`.
private noncomputable def weight (K : List Label) (a : Fin K.length → ℝ) (i : Label) : ℝ :=
  ∑ j, if K[j] = i then a j else 0

-- Whether a node with total weights `w` and threshold `t` outputs `+1` on the example given by `S`.
private noncomputable def fires (w : Label → ℝ) (t : ℝ) (S : List Label) : Bool :=
  decide (t < (S.map w).sum)

private theorem fires_congr {w v : Label → ℝ} {S : List Label} (h : ∀ i ∈ S, w i = v i) (t : ℝ) :
    fires w t S = fires v t S := by rw [fires, fires, List.map_congr_left h]

private theorem threshold_eq {m : ℕ} (a : Fin m → ℝ) (t : ℝ) (z : Fin m → ℝ) :
    threshold a t z = sign (decide (t < a ⬝ᵥ z)) := by simp [threshold, sign]

private theorem threshold_row {K S : List Label} (hS : S.Nodup) (a : Fin K.length → ℝ) (t : ℝ) :
    threshold a t (inputs K.length (row K S)) = sign (fires (weight K a) t S) := by
  have h (j : Fin K.length) : a j * inputs K.length (row K S) j =
      if K[j] ∈ S then a j else 0 := by simp [inputs, row]
  simp only [threshold_eq, fires, dotProduct, h, ← List.sum_toFinset _ hS]
  unfold weight
  rw [Finset.sum_comm]
  simp

-- The first input with a given label can carry its whole weight.
private theorem exists_weight (K : List Label) (w : Label → ℝ) :
    ∃ a, ∀ i ∈ K, weight K a i = w i := by
  refine ⟨fun j => if K.idxOf K[j] = j then w K[j] else 0, fun i hi => ?_⟩
  rw [weight, Fintype.sum_eq_single ⟨K.idxOf i, List.idxOf_lt_length_iff.mpr hi⟩]
  · simp
  · grind

-- If the output of a node on the unit vector of each label in a nonempty set `S` differs from its
-- output on the zero vector, then so does its output on the example given by `S`.
private theorem fires_ne {w : Label → ℝ} {t : ℝ} {S : List Label} (hS : S ≠ [])
    (h : ∀ i ∈ S, fires w t [i] ≠ fires w t []) : fires w t S ≠ fires w t [] := by
  induction S with
  | nil => exact absurd rfl hS
  | cons i S ih =>
    have hi := h i List.mem_cons_self
    rcases S with _ | ⟨j, S⟩
    · exact hi
    · have hj := ih (by simp) fun k hk => h k (List.mem_cons_of_mem _ hk)
      simp only [fires, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ne_eq,
        decide_eq_decide] at hi hj ⊢
      grind

-- The output node as a function of the outputs of the hidden nodes, `true` standing for `+1`.
private noncomputable def outNode (c : Fin 2 → ℝ) (c₀ : ℝ) (p q : Bool) : Bool :=
  decide (c₀ < c 0 * sign p + c 1 * sign q)

private theorem output_row {K S : List Label} (hS : S.Nodup) (a b : Fin K.length → ℝ) (t u : ℝ)
    (c : Fin 2 → ℝ) (c₀ : ℝ) (y : Bool) :
    output a b t u c c₀ (inputs K.length (row K S)) = sign y ↔
      outNode c c₀ (fires (weight K a) t S) (fires (weight K b) u S) = y := by
  have inj : Function.Injective (sign : Bool → ℝ) := by
    intro p q
    cases p <;> cases q <;> norm_num [sign]
  rw [output, threshold_row hS, threshold_row hS, threshold_eq, inj.eq_iff, outNode]
  simp [dotProduct, Fin.sum_univ_two]

/-! ### The training set of a family of triples -/

-- The labels of the sets in `F`, after those of a gadget: `(0, 4)`, `(0, 5)` and `(0, 6)`.
private def labels (F : List (List Label)) : List Label := [(0, 4), (0, 5), (0, 6)] ++ F.flatten

-- The zero vector, the sets of `F` and two examples of the gadget are positive. The unit vectors
-- and one more example of the gadget are negative.
private def examples (F : List (List Label)) : List (List Label × Bool) :=
  [([], true), ([(0, 4), (0, 6)], true), ([(0, 5), (0, 6)], true),
    ([(0, 4), (0, 5), (0, 6)], false)] ++
      (labels F).map (fun i => ([i], false)) ++ F.map fun S => (S, true)

private def trainingSet (F : List (List Label)) : TrainingThreeNodeNeuralNetworkInstance :=
  ((labels F).length, (examples F).map fun e => (row (labels F) e.1, e.2))

-- Three different labels, none of them in the gadget.
private def IsTriple (S : List Label) : Prop :=
  ∃ i j k : Label, S = [i, j, k] ∧ S.Nodup ∧ i.2 < 4 ∧ j.2 < 4 ∧ k.2 < 4

-- `s` splits the labels into two parts, and every set of `F` meets both.
private def Splits (s : Label → Bool) (F : List (List Label)) : Prop :=
  ∀ S ∈ F, ∀ b, ∃ i ∈ S, s i ≠ b

private theorem subset_labels {F : List (List Label)} {S : List Label} (hS : S ∈ F) :
    S ⊆ labels F :=
  fun _ hi => List.mem_append_right _ (List.mem_flatten_of_mem hS hi)

private theorem unit_mem {F : List (List Label)} {i : Label} (hi : i ∈ labels F) :
    ([i], false) ∈ examples F := by simp [examples, hi]

private theorem feasible_iff_fires {F : List (List Label)} (hF : ∀ S ∈ F, S.Nodup) :
    TrainingThreeNodeNeuralNetworkFeasible (trainingSet F) ↔
      ∃ (w v : Label → ℝ) (t u : ℝ) (c : Fin 2 → ℝ) (c₀ : ℝ), ∀ e ∈ examples F,
        outNode c c₀ (fires w t e.1) (fires v u e.1) = e.2 := by
  have good (e : List Label × Bool) (he : e ∈ examples F) : e.1.Nodup ∧ e.1 ⊆ labels F := by
    simp only [examples, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with ((rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩) | ⟨S, hS, rfl⟩
    iterate 4 simp [labels]
    · simpa using hi
    · exact ⟨hF S hS, subset_labels hS⟩
  simp only [TrainingThreeNodeNeuralNetworkFeasible, trainingSet, List.forall_mem_map]
  constructor
  · rintro ⟨a, b, t, u, c, c₀, h⟩
    exact ⟨_, _, t, u, c, c₀, fun e he => (output_row (good e he).1 a b t u c c₀ _).mp (h e he)⟩
  · rintro ⟨w, v, t, u, c, c₀, h⟩
    obtain ⟨a, ha⟩ := exists_weight (labels F) w
    obtain ⟨b, hb⟩ := exists_weight (labels F) v
    refine ⟨a, b, t, u, c, c₀, fun e he => (output_row (good e he).1 a b t u c c₀ _).mpr ?_⟩
    have hs := (good e he).2
    rw [← h e he, fires_congr fun i hi => ha i (hs hi), fires_congr fun i hi => hb i (hs hi)]

-- If the network output stayed `+1` when the first hidden node changed its output on the zero
-- vector, the second one would have the same output on all nonzero gadget examples. The first one
-- alone would then separate two positive examples from two negative ones with the same sum.
private theorem flip_first {F : List (List Label)} {w v : Label → ℝ} {t u : ℝ}
    {g : Bool → Bool → Bool}
    (h : ∀ e ∈ examples F, g (fires w t e.1) (fires v u e.1) = e.2) :
    g (!fires w t []) (fires v u []) = false := by
  by_contra hg
  have hq (p : Bool) : g p (fires v u []) = true := by
    have : g (fires w t []) (fires v u []) = true := h ([], true) (by simp [examples])
    cases p <;> cases hw : fires w t [] <;> simp_all
  have hv (S : List Label) (hS : S ≠ []) (hn : S ⊆ [(0, 4), (0, 5), (0, 6)]) :
      fires v u S = !fires v u [] := by
    refine Bool.eq_not.mpr (fires_ne hS fun i hi he => ?_)
    have := h _ (unit_mem (List.mem_append_left _ (hn hi)))
    simp [he, hq] at this
  have h₁ := h ([(0, 4), (0, 6)], true) (by simp [examples])
  have h₂ := h ([(0, 5), (0, 6)], true) (by simp [examples])
  have h₃ := h ([(0, 4), (0, 5), (0, 6)], false) (by simp [examples])
  have h₄ := h ([(0, 6)], false) (unit_mem (by simp [labels]))
  dsimp only at h₁ h₂ h₃ h₄
  rw [hv _ (by simp) (by simp)] at h₁ h₂ h₃ h₄
  have k₁ : fires w t [(0, 4), (0, 6)] ≠ fires w t [(0, 6)] := fun e => by simp [e, h₄] at h₁
  have k₂ : fires w t [(0, 5), (0, 6)] ≠ fires w t [(0, 6)] := fun e => by simp [e, h₄] at h₂
  have k₃ : fires w t [(0, 4), (0, 6)] ≠ fires w t [(0, 4), (0, 5), (0, 6)] :=
    fun e => by simp [e, h₃] at h₁
  clear * - k₁ k₂ k₃
  simp only [fires, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ne_eq,
    decide_eq_decide] at k₁ k₂ k₃
  grind

private theorem feasible_iff {F : List (List Label)} (hF : ∀ S ∈ F, IsTriple S) :
    TrainingThreeNodeNeuralNetworkFeasible (trainingSet F) ↔ ∃ s, Splits s F := by
  rw [feasible_iff_fires fun S hS => by obtain ⟨_, _, _, -, h, -⟩ := hF S hS; exact h]
  constructor
  · rintro ⟨w, v, t, u, c, c₀, h⟩
    -- The hidden nodes have the same outputs on every positive example as on the zero vector.
    have h₀ : outNode c c₀ (fires w t []) (fires v u []) = true :=
      h ([], true) (by simp [examples])
    have h₁ : outNode c c₀ (!fires w t []) (fires v u []) = false := flip_first h
    have h₂ : outNode c c₀ (fires w t []) (!fires v u []) = false :=
      flip_first (g := fun p q => outNode c c₀ q p) h
    have same (p q : Bool) (hp : outNode c c₀ p q = true) :
        p = fires w t [] ∧ q = fires v u [] := by
      cases hw : fires w t [] <;> cases hv : fires v u [] <;> cases p <;> cases q <;>
        simp [outNode, sign, hw, hv] at h₀ h₁ h₂ hp ⊢ <;> linarith
    refine ⟨fun i => fires w t [i], fun S hS b => ?_⟩
    obtain ⟨hw, hv⟩ := same _ _ (h (S, true) (by simp [examples, hS]))
    have hne : S ≠ [] := by obtain ⟨_, _, _, rfl, -⟩ := hF S hS; simp
    by_contra! hb
    by_cases he : b = fires w t []
    · refine fires_ne hne (fun i hi hq => ?_) hv
      have := h _ (unit_mem (subset_labels hS hi))
      simp [hb i hi, he, hq, h₀] at this
    · exact fires_ne hne (fun i hi hq => he ((hb i hi).symm.trans hq)) hw
  · rintro ⟨s, hs⟩
    -- The first hidden node tests whether a set meets one part and the second whether it meets the
    -- other part. The output node takes their conjunction.
    let w (i : Label) : ℝ :=
      if i.2 < 4 then (if s i then 2 else -1) else if i.2 = 6 then 1 else -1
    let v (i : Label) : ℝ :=
      if i.2 < 4 then (if s i then -1 else 2) else if i.2 = 6 then -1 else 1
    have both (p q : Bool) : outNode ![1, 1] 1 p q = (p && q) := by
      cases p <;> cases q <;> norm_num [outNode, sign]
    refine ⟨w, v, -1 / 2, -1 / 2, ![1, 1], 1, fun e he => ?_⟩
    rw [both]
    simp only [examples, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with ((rfl | rfl | rfl | rfl) | ⟨i, -, rfl⟩) | ⟨S, hS, rfl⟩
    iterate 4 norm_num [fires, w, v]
    · by_cases h : i.2 < 4
      · cases hi : s i <;> norm_num [fires, w, v, h, hi]
      · by_cases h' : i.2 = 6 <;> norm_num [fires, w, v, h, h']
    · obtain ⟨i, j, k, rfl, -, hi, hj, hk⟩ := hF S hS
      have h₁ := hs _ hS true
      have h₂ := hs _ hS false
      revert h₁ h₂
      cases h₃ : s i <;> cases h₄ : s j <;> cases h₅ : s k <;>
        norm_num [fires, w, v, hi, hj, hk, h₃, h₄, h₅]

/-! ### The family of a graph -/

private abbrev Edges := List (ℕ × ℕ)

private def palette (v : ℕ) : List Label := (List.range 3).map fun k => (v, k)

-- The label `(v, k)` with `k < 3` stands for color `k` at the vertex `v`. In a splitting, the
-- colors on the side of `(0, 3)` are available: some color is available at each end of an edge,
-- and no color is available at both ends.
private def family (es : Edges) : List (List Label) :=
  es.flatMap fun e => [palette e.1, palette e.2] ++
    (List.range 3).map fun k => [(e.1, k), (e.2, k), (0, 3)]

private theorem mem_family {es : Edges} {S : List Label} : S ∈ family es ↔
    ∃ e ∈ es, S = palette e.1 ∨ S = palette e.2 ∨ ∃ k < 3, S = [(e.1, k), (e.2, k), (0, 3)] := by
  simp [family, eq_comm]

private theorem isTriple_family {es : Edges} (hne : ∀ e ∈ es, e.1 ≠ e.2) {S : List Label}
    (hS : S ∈ family es) : IsTriple S := by
  have hp (v : ℕ) : IsTriple (palette v) := by
    change IsTriple [(v, 0), (v, 1), (v, 2)]
    exact ⟨_, _, _, rfl, by simp, by simp⟩
  obtain ⟨e, he, rfl | rfl | ⟨k, hk, rfl⟩⟩ := mem_family.mp hS
  · exact hp _
  · exact hp _
  · exact ⟨_, _, _, rfl, by simp [hne e he]; omega, by simp; omega⟩

private theorem splits_family_iff (es : Edges) :
    (∃ s, Splits s (family es)) ↔ ∃ f, ColProper f es := by
  constructor
  · rintro ⟨s, hs⟩
    have color (v : ℕ) : ∃ k : Fin 3, palette v ∈ family es → s (v, k) = s (0, 3) := by
      by_cases h : palette v ∈ family es
      · obtain ⟨_, hi, hne⟩ := hs _ h (!s (0, 3))
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
        exact ⟨⟨k, List.mem_range.mp hk⟩, fun _ => by simpa using hne⟩
      · exact ⟨0, fun h' => (h h').elim⟩
    choose f hf using color
    refine ⟨f, fun e he h => ?_⟩
    have h₁ := hf e.1 (mem_family.mpr ⟨e, he, .inl rfl⟩)
    have h₂ := hf e.2 (mem_family.mpr ⟨e, he, .inr (.inl rfl)⟩)
    have h₃ := hs _ (mem_family.mpr ⟨e, he, .inr (.inr ⟨_, (f e.1).isLt, rfl⟩)⟩) (s (0, 3))
    rw [h] at h₁ h₃
    simp [h₁, h₂] at h₃
  · rintro ⟨f, hf⟩
    refine ⟨fun i => decide (i.2 = 3 ∨ i.2 = f i.1), fun S hS b => ?_⟩
    have hp (v : ℕ) : ∃ i ∈ palette v, decide (i.2 = 3 ∨ i.2 = f i.1) ≠ b := by
      have := (f v).isLt
      change ∃ i ∈ [(v, 0), (v, 1), (v, 2)], _
      cases b <;> simp <;> omega
    obtain ⟨e, he, rfl | rfl | ⟨k, hk, rfl⟩⟩ := mem_family.mp hS
    · exact hp _
    · exact hp _
    · have := hf e he
      cases b <;> simp
      omega

/-! ### Polynomial time on canonical encodings -/

open BitstringEncoding Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open GraphColoring.Hardness GraphColoring.Transducer
open PolyRaw (pair fst snd const cons nil length natEq natLt listMap listFlatMap)

private theorem polyMem : PolyRaw fun p : Label × List Label => decide (p.1 ∈ p.2) := by
  have heq : PolyRaw fun p : Label × Label => decide (p.1 = p.2) :=
    (PolyRaw.boolOp Bool.and ((pair (fst.comp fst) (snd.comp fst)).comp natEq)
      ((pair (fst.comp snd) (snd.comp snd)).comp natEq)).congr fun p => by simp [Prod.ext_iff]
  have hf : PolyRaw fun p : Label × List Label =>
      p.2.flatMap fun j => if decide (p.1 = j) then [j] else [] :=
    listFlatMap snd (((pair (fst.comp fst) snd).comp heq).ite snd.singleton nil)
  refine ((pair (const 0) (hf.comp length)).comp natLt).congr fun p => ?_
  simp [List.length_pos_iff_exists_mem, -List.length_flatMap]

private theorem polyTrainingSet : PolyRaw trainingSet := by
  have hl : PolyRaw labels := (const _).append PolyRaw.flatten
  have he : PolyRaw examples :=
    ((const _).append (listMap (f := fun _ i => ([i], false)) hl
      (pair snd.singleton (const false)))).append
        (listMap (f := fun _ S => (S, true)) PolyRaw.id (pair snd (const true)))
  exact pair (hl.comp length) (listMap he (pair
    (listMap (fst.comp hl) ((pair snd (fst.comp (snd.comp fst))).comp polyMem)) (snd.comp snd)))

private theorem polyFamily : PolyRaw family := by
  have hp : PolyRaw palette := listMap (const (List.range 3)) (pair fst snd)
  have hu : PolyRaw fun p : Edges × ℕ × ℕ => p.2.1 := snd.comp fst
  have hv : PolyRaw fun p : Edges × ℕ × ℕ => p.2.2 := snd.comp snd
  exact listFlatMap PolyRaw.id ((cons (hu.comp hp) (hv.comp hp).singleton).append
    (listMap (const (List.range 3)) (cons (pair (fst.comp hu) snd)
      (cons (pair (fst.comp hv) snd) (const _)))))

private def fromGraph (g : GraphColoring.GraphColoringInstance) :
    TrainingThreeNodeNeuralNetworkInstance := trainingSet (family g.2.1)

private theorem fromGraph_correct {n : ℕ} {es : Edges} (hw : GraphColoring.WellFormed (n, es, 3)) :
    trainingThreeNodeNeuralNetworkDec (bitEncode (fromGraph (n, es, 3))) =
      GraphColoring.graphColoringDec (bitEncode (n, es, 3)) := by
  have hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩
  have wf : WellFormed (fromGraph (n, es, 3)) := by
    intro e he
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp he
    exact List.length_map _
  rw [Bool.eq_iff_iff]
  simp only [trainingThreeNodeNeuralNetworkDec, GraphColoring.graphColoringDec,
    bitDecode_bitEncode, decide_eq_true_eq, hw, wf, true_and]
  rw [fromGraph, feasible_iff fun S => isTriple_family fun e he => (hb e he).2.2,
    splits_family_iff]
  exact (colorable_iff_exists_colProper hb).symm

/-- **SAT reduces to TRAINING A 3-NODE NEURAL NETWORK.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Blum and Rivest (1992). -/
public theorem satDec_polyManyOneRed_trainingThreeNodeNeuralNetwork :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec trainingThreeNodeNeuralNetworkDec := by
  obtain ⟨F, hF, he⟩ : PolyRaw fromGraph := ((snd.comp fst).comp polyFamily).comp polyTrainingSet
  refine ⟨F ∘ convF ∘ reduceCol, (isPolyTime_reduceCol.comp isPolyTime_convF).comp hF,
    fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hw := wellFormed_target (n := n) (es := es) fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx, convF_encodeE,
    he, ← graphColoringDec_target hb]
  exact (fromGraph_correct hw).symm

end MetaMathlibExt.Complexity.NPComplete.TrainingThreeNodeNeuralNetwork
