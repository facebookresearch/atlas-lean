/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ConstrainedTriangulationDefs
import CSLibExt.Complexity.NPComplete.ConstrainedTriangulation.Complete
import CSLibExt.Complexity.NPComplete.ConstrainedTriangulation.Reduction
import CSLibExt.Complexity.NPComplete.ConstrainedTriangulation.Sound
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range

/-!
# SAT reduces to CONSTRAINED TRIANGULATION

`satDec_polyManyOneRed_constrainedTriangulation`: a polynomial-time many-one reduction from SAT to
CONSTRAINED TRIANGULATION.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open GraphColoring.Transducer (convF isPolyTime_convF)

private abbrev Bits := List Bool

/-! ### The reduction -/

/-- The edge list of the 3-COLOR instance `convF x`, empty if `convF x` does not decode. -/
private def edgesOf (x : Bits) : List (ℕ × ℕ) :=
  (bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ) (convF x)).elim [] fun i => i.2.1

/-- The edge test of the 3-COLOR instance. -/
private def memOf (x : Bits) (u w : ℕ) : Bool := decide ((u, w) ∈ edgesOf x)

/-- The edges of the grid for the input `x`. -/
private def linksOf (x : Bits) : List (ℕ × ℕ) := gridLinks x.length (memOf x)

/-- The CONSTRAINED TRIANGULATION instance for the input `x`. -/
private def gridOf (x : Bits) : ConstrainedTriangulationInstance :=
  gridInstance (3 * (x.length * x.length)) (4 * x.length) (linksOf x)

/-- The reduction on bit strings. -/
private def gridWord (x : Bits) : Bits := bitEncode (gridOf x)

/-! ### Polynomial time -/

attribute [local fun_prop] BinaryNatGcd.mod2 BinaryNatGcd.le2 PolyRaw.flatMap_const

variable {X : Type} [BitstringEncoding X] {x : X → Bits} {K R i j : X → ℕ}

/-- If `n` is computable in unary in polynomial time and `x` is raw polynomial-time, then so is the
list of the numbers below `n (x a)`. -/
private theorem raw_range {n : Bits → ℕ} (hn : PolyCount n) (hx : PolyRaw x) :
    PolyRaw fun a => List.range (n (x a)) :=
  hx.comp ((PolyRaw.of_bits hn).range_length_comp.congr fun b => by rw [List.length_replicate])

private theorem count_columns : PolyCount fun b => 3 * (b.length * b.length) + 1 :=
  ((PolyCount.const 3).mul ((PolyCount.length polyId).mul (.length polyId))).add (.const 1)

private theorem count_rows : PolyCount fun b => 4 * b.length + 1 :=
  ((PolyCount.const 4).mul (.length polyId)).add (.const 1)

@[local fun_prop]
private theorem raw_baseTest (p : Part) (hK : PolyRaw K) (hR : PolyRaw R) (hi : PolyRaw i)
    (hj : PolyRaw j) : PolyRaw fun a => baseTest (K a) (R a) p (i a) (j a) := by
  have zone (z : Zone) {K i : X → ℕ} (hK : PolyRaw K) (hi : PolyRaw i) :
      PolyRaw fun a => z.test (K a) (i a) := by
    cases z <;> unfold Zone.test <;> fun_prop
  refine .and_comp (.and_comp (zone _ hK hi) (zone _ hR hj)) ?_
  cases p <;> fun_prop

@[local fun_prop]
private theorem raw_linkCode (e : Link) (hK : PolyRaw K) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw fun a => linkCode (K a) (i a) (j a) e := by
  delta linkCode codeOf shift
  fun_prop

@[local fun_prop]
private theorem raw_edgesOf (hx : PolyRaw x) : PolyRaw fun a => edgesOf (x a) := by
  refine hx.comp (PolyRaw.of_bits (isPolyTime_convF.comp (PolyRaw.decodeElim ?_ ?_
    (g := fun i : ℕ × List (ℕ × ℕ) × ℕ => i.2.1) (by fun_prop) [])))
  · repeat first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
  · repeat first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list

@[local fun_prop]
private theorem raw_linksOf (hx : PolyRaw x) : PolyRaw fun a => linksOf (x a) := by
  delta linksOf gridLinks baseLinks litLinks litTest memOf
  exact .append (.listFlatMap (raw_range count_rows hx) (.listFlatMap
    (raw_range count_columns (by fun_prop)) (by fun_prop))) (by fun_prop)

private theorem off_eq (n : ℕ) : offX n = [6, 4, 3, 2, 0, 2, 3].getD n 4 ∧
    offY n = [3, 4, 6, 4, 3, 2, 0].getD n 2 := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> exact ⟨rfl, rfl⟩

private theorem isPolyTime_gridWord : IsPolyTime gridWord := by
  have hn := (PolyCount.const 8).mul (count_columns.mul count_rows)
  have h₁ := raw_range hn .id
  have h₂ := raw_range hn (.fst (β := ℕ))
  obtain ⟨F, hF, h⟩ : PolyRaw gridOf := by
    delta gridOf gridInstance coordOf
    simp only [pos, nodeOf, off_eq]
    exact .pair (by fun_prop) (.pair (.filter_comp (.listFlatMap h₁ (.listMap h₂ (by fun_prop)))
      (by fun_prop)) (.listMap h₁ (by fun_prop)))
  have bits : PolyRaw fun x : Bits => bitEncode x :=
    .congr (f := fun x : Bits => x.flatMap fun b => [true, b, false]) (by fun_prop) fun x => by
      induction x with
      | nil => rfl
      | cons b x ih => rw [List.flatMap_cons, ih]; rfl
  exact (funext h : _ = gridWord) ▸ bits.isPolyTime.comp hF

/-! ### Correctness -/

private theorem length_bound {n : ℕ} {es : List (ℕ × ℕ)} (hb : ∀ e ∈ es, e.1 ≠ e.2) :
    n + 3 * es.length ≤ (encodeE n es).length := by
  induction es with
  | nil => simp [encodeE]
  | cons e es ih =>
    have hne := hb e List.mem_cons_self
    specialize ih (fun f hf => hb f (List.mem_cons_of_mem _ hf))
    simp only [encodeE, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_replicate, List.length_nil] at ih ⊢
    omega

private theorem gridWord_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = constrainedTriangulationDec (gridWord (encodeE n es)) := by
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have bound := length_bound (n := n) fun e he => (hb e he).2.2
  have hg : ∀ e ∈ GraphColoring.Hardness.gad n es,
      e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨h₁, h₂, h₃, -⟩ := (GraphColoring.Hardness.wellFormed_target hr).2 e he
    exact ⟨h₁, h₂, h₃⟩
  have hgN : ∀ e ∈ GraphColoring.Hardness.gad n es,
      e.1 < (encodeE n es).length ∧ e.2 < (encodeE n es).length ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(hg e he).1.trans_le bound, (hg e he).2.1.trans_le bound, (hg e he).2.2⟩
  have hmem : memOf (encodeE n es) =
      fun u w => decide ((u, w) ∈ GraphColoring.Hardness.gad n es) := by
    funext u w
    rw [memOf, edgesOf, GraphColoring.Hardness.convF_encodeE, bitDecode_bitEncode]
    rfl
  have hN : 0 < (encodeE n es).length := by
    simp only [encodeE, List.length_append, List.length_cons]
    omega
  have hreal := realizes_gridInstance (K := 3 * ((encodeE n es).length * (encodeE n es).length))
    (R := 4 * (encodeE n es).length) (l := linksOf (encodeE n es))
    (lit := colorLit (encodeE n es).length (memOf (encodeE n es))) fun a b => mem_gridLinks
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr,
    ← GraphColoring.Hardness.colorable_target_iff hb,
    show (GraphColoring.Graph (GraphColoring.Hardness.target n es)).Colorable 3 ↔
      (edgeGraph (n + 3 * es.length) (GraphColoring.Hardness.gad n es)).Colorable 3 from Iff.rfl,
    colorable_iff_exists_colProper hg, ← colorLit_iff hgN, ← hmem]
  simp only [gridWord, gridOf, constrainedTriangulationDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [and_iff_right (wellFormed_gridInstance _ _ _)]
  constructor
  · rintro ⟨y, hy⟩
    exact feasible_of_assignment hreal (Nat.mul_pos (by norm_num) (Nat.mul_pos hN hN))
      (by omega) (by omega) hy
  · intro hf
    exact exists_assignment hreal (by omega) (by omega) hf

/-- **SAT reduces to CONSTRAINED TRIANGULATION.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Lloyd (1977) (abstract). -/
public theorem satDec_polyManyOneRed_constrainedTriangulation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec constrainedTriangulationDec := by
  refine ⟨gridWord ∘ reduceCol, isPolyTime_reduceCol.comp isPolyTime_gridWord, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx]
  exact gridWord_correct hb

end MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation
