/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
import CSLibExt.Computability.Complexity.KeyTheorems.BakerGillSolovay
import CSLibExt.Computability.Complexity.PairEncodingConverter
import Mathlib.Data.Finsupp.Encodable
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Complexity.BooleanFunctions.KKL.KKLfromHC
import CSLibExt.Complexity.BooleanFunctions.Revealment
import MathlibExt.Complexity.BalancedTribesInfluence
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Probability.Configuration.BernoulliErgodicity
import MathlibExt.Analysis.SpecialFunctions.PolynomialExponentialBound
import MathlibExt.MeasureTheory.Measure.InfinitePiSplit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.NormNum

/-!
# The Bennett–Gill random-oracle separation

When oracle membership bits for distinct finite binary words are independent and fair,
relativized P and NP differ almost surely.

## References

* [C. H. Bennett and J. Gill, *Relative to a Random Oracle A, Pᴬ ≠ NPᴬ ≠ co-NPᴬ with Probability 1*
  (Theorem 1)][bennettgill1981random]
-/

namespace Cslib.BennettGillWanted

open MeasureTheory Cslib.Complexity.Classes MetaMathlibExt MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding.StreamScan

private abbrev Word := List Bool
private abbrev Input := Word × List (Word × Bool)

private def address (z : Word) (j : ℕ) : Word := delimit z ++ List.replicate j true

private def query (a : Input) : Word := address a.1 a.2.length

private theorem polyQuery : IsPolyTime query := by
  let enc (_ : Unit) (b : Bool) : Unit × Word := ((), [true, b, false])
  have henc (x : Word) : scan enc (fun _ => []) () x = bitEncode x := by
    induction x with
    | nil => rfl
    | cons b x ih => exact congrArg (true :: b :: false :: ·) ih
  have hm (h : List (Word × Bool)) : marks [true] (bitEncode h) = List.replicate h.length true := by
    change marks [true] ((h.map bitEncode).map delimit).flatten = _
    rw [marks_frames]
    simp
  have hleft := ((polyField true false).comp (polyBlocks [] (fun b => [b]) (fun _ => []))
    (g := unframeBits)).comp polyDelimit
  have hright := (polyField false true).comp (g := marks [true]) (polyBlocks ..)
  apply polyEncoded ((polyAppend hleft hright).comp (polyScan enc (fun _ => []) ()))
  rintro ⟨z, h⟩
  simp only [Function.comp_apply, henc]
  change bitEncode (delimit (unframeBits (field _ _ (delimit (bitEncode z) ++ bitEncode h))) ++
    marks [true] (field _ _ (delimit (bitEncode z) ++ bitEncode h))) = _
  simp [field_delimit, unframeBits_encode, hm, query, address]

private def finish (a : Input) : Bool := a.2.all Prod.snd

private theorem polyFinish : IsPolyTime finish := by
  let lastBits := blocks [] (fun _ => []) Option.toList
  have hbits (h : List (Word × Bool)) : lastBits (bitEncode h) = h.map Prod.snd := by
    induction h with
    | nil => exact blocks_nil ..
    | cons p h ih =>
      rcases p with ⟨q, b⟩
      change blocks _ _ _ (delimit (delimit (bitEncode q) ++ [b]) ++ bitEncode h) = _
      rw [blocks_frame]
      have he (l : Word) : l.flatMap (fun _ => ([] : Word)) = [] := by
        induction l <;> simp_all
      simpa [he, lastBits] using congrArg (b :: ·) ih
  let step (q b : Bool) : Bool × Word := (q && b, [])
  have hscan (l : Word) (q : Bool) : scan step (fun b => [b]) q l = [q && l.all id] := by
    induction l generalizing q with
    | nil => simp [scan]
    | cons b l ih => simp [scan, step, ih, Bool.and_assoc]
  apply polyEncoded (((polyField false true).comp (g := lastBits) (polyBlocks ..)).comp
    (polyScan step (fun b => [b]) true))
  rintro ⟨z, h⟩
  change scan _ _ true (lastBits (field false true (delimit (bitEncode z) ++ bitEncode h))) =
    [h.all Prod.snd]
  simp [field_delimit, hbits, hscan, List.all_map]

private theorem evalQuery (A : Word → Bool) (z : Word) (cap k : ℕ) (h : List (Word × Bool))
    (hc : (delimit z).length + h.length + k ≤ cap) :
    evalOracle cap query finish A z k h = true ↔ h.all Prod.snd = true ∧
      ∀ j, h.length ≤ j → j < h.length + k → A (address z j) = true := by
  induction k generalizing h with
  | zero => exact ⟨fun ha => ⟨ha, fun _ hj hk => by omega⟩, And.left⟩
  | succ k ih =>
    have hq : (query (z, h)).length ≤ cap := by
      simp only [query, address, List.length_append, List.length_replicate]
      omega
    rw [evalOracle, ite_eq_left hq, ih]
    · simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        query, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
      constructor
      · rintro ⟨⟨hall, hfirst⟩, hrest⟩
        refine ⟨hall, fun j hj hk => ?_⟩
        rcases hj.eq_or_lt with rfl | hj
        · exact hfirst
        · exact hrest j (by omega) (by omega)
      · rintro ⟨hall, hrun⟩
        exact ⟨⟨hall, hrun _ le_rfl (by omega)⟩, fun j hj hk => hrun j (by omega) (by omega)⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega

-- Each witness selects a row of independent oracle bits. The verifier checks the whole row.
open Classical in
private noncomputable def language (A : Word → Bool) : DecisionProblem := fun x =>
  decide (∃ w : Word, w.length ≤ x.length ∧
    ∀ j < x.length, A (address (bitEncode (x, w)) j) = true)

private theorem language_mem (A : Word → Bool) : language A ∈ NPWithOracle A := by
  refine ⟨Polynomial.X, Polynomial.C 19 * Polynomial.X + Polynomial.C 3,
    query, finish, polyQuery, polyFinish, fun x => ?_⟩
  simp only [language, decide_eq_true_eq, Polynomial.eval_X, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C]
  refine exists_congr fun w => and_congr_right fun hw => ?_
  rw [evalQuery]
  · simp
  · change (delimit (delimit (bitEncode x) ++ bitEncode w)).length + 0 + x.length ≤ _
    simp only [length_delimit, List.length_append,
      Cslib.Complexity.DenseSAT.Converter.length_bitEncode_list]
    omega

open StatMech StatMech.OSSS
open scoped BigOperators

private noncomputable def bitValue (b : Bool) : ℝ := if b then 1 else 0

private theorem fairExpect {E : Type} [Fintype E] [DecidableEq E] (g : ConfigSpace E → ℝ) :
    expect (bernoulliWeight (1 / 2)) g = 𝔼 x, g x :=
  (StatMech.Probability.khc_expect_half g).trans (StatMech.Probability.bnt_uexp_eq_expect g)

private abbrev Grid (s w : ℕ) := Fin (s + 1) × Fin (w + 1)

private def tribes {s w : ℕ} (x : ConfigSpace (Grid s w)) : Bool :=
  decide (∃ i, Function.curry x i = fun _ => true)

private theorem tribes_miss (s w : ℕ) :
    (𝔼 x : ConfigSpace (Grid s w), bitValue (!(tribes x))) =
      (1 - 1 / (2 : ℝ) ^ (w + 1)) ^ (s + 1) := by
  let f (x : Fin (s + 1) → BooleanCube.BoolCube (w + 1)) :=
    decide (∃ i, x i = fun _ => true)
  refine (Fintype.expect_equiv (Equiv.curry _ _ _) _ (fun x => if f x then 0 else 1) ?_).trans
    (BooleanCube.tribes_pivotality s w).1
  intro x
  change bitValue (!(tribes x)) = if tribes x then 0 else 1
  cases tribes x <;> rfl

private theorem tribes_infl {s w : ℕ} (e : Grid s w) :
    infl (bernoulliWeight (1 / 2)) (fun x => bitValue (tribes x)) e =
      2 * (1 / (2 : ℝ) ^ (w + 1)) * (1 - 1 / (2 : ℝ) ^ (w + 1)) ^ s := by
  let f (x : Fin (s + 1) → BooleanCube.BoolCube (w + 1)) :=
    decide (∃ i, x i = fun _ => true)
  rw [infl, fairExpect]
  refine (Fintype.expect_equiv (Equiv.curry _ _ _) _ (fun x =>
    if f (Function.update x e.1 (BooleanCube.flipCoord (x e.1) e.2)) ≠ f x then 1 else 0)
    ?_).trans ((BooleanCube.tribes_pivotality s w).2.1 e.1 e.2)
  intro x
  change |bitValue (tribes (Function.update x e true)) -
      bitValue (tribes (Function.update x e false))| =
    if f (Function.update (Function.curry x) e.1
      (BooleanCube.flipCoord (Function.curry x e.1) e.2)) ≠ tribes x then 1 else 0
  rw [BooleanCube.flipCoord, ← Function.curry_update x e (!(Function.curry x e.1 e.2))]
  change _ = if tribes (Function.update x e (!(x e))) ≠ tribes x then 1 else 0
  have hu : Function.update x e (x e) = x := Function.update_eq_self ..
  cases h : x e <;> rw [h] at hu <;> simp only [Bool.not_false, Bool.not_true]
  · rw [hu]
    cases tribes x <;> cases tribes (Function.update x e true) <;> norm_num [bitValue]
  · rw [hu]
    cases tribes x <;> cases tribes (Function.update x e false) <;> norm_num [bitValue]

private theorem error_add_cov {E : Type} [Fintype E] [DecidableEq E]
    (T : DecisionTree E) (f : ConfigSpace E → Bool) :
    let p := 𝔼 x, bitValue (f x)
    (1 - p) * p ≤ (𝔼 x, if T.eval x ≠ f x then (1 : ℝ) else 0) +
      cov (bernoulliWeight (1 / 2)) T.evalR (fun x => bitValue (f x)) := by
  intro p
  have hp : 0 ≤ p := Finset.expect_nonneg fun x _ => by cases f x <;> norm_num [bitValue]
  have hp' : p ≤ 1 := Finset.expect_le Finset.univ_nonempty fun x _ => by
    cases f x <;> norm_num [bitValue]
  have h (x : ConfigSpace E) : (1 - p) * bitValue (f x) ≤
      (if T.eval x ≠ f x then (1 : ℝ) else 0) + T.evalR x * bitValue (f x) - p * T.evalR x := by
    cases ht : T.eval x <;> cases hf : f x <;> simp [bitValue, DecisionTree.evalR, ht] <;> linarith
  have hav := Finset.expect_le_expect (s := Finset.univ) fun x _ => h x
  simp only [Finset.expect_sub_distrib, Finset.expect_add_distrib, ← Finset.mul_expect] at hav
  rw [cov, fairExpect, fairExpect, fairExpect]
  change _ ≤ _ + (_ - _ * p)
  linarith

-- A depth-d tree cannot track the tribes function unless d is comparable to the block count.
private theorem tree_error {s w : ℕ} (T : DecisionTree (Grid s w)) :
    let r := 1 / (2 : ℝ) ^ (w + 1)
    let m := (1 - r) ^ (s + 1)
    m * (1 - m) - (Revealment.depth T : ℝ) * (2 * r) ≤
      𝔼 x, if T.eval x ≠ tribes x then (1 : ℝ) else 0 := by
  intro r m
  let ν := bernoulliWeight (E := Grid s w) (1 / 2)
  have hν : IsProbWeight ν := bernoulliWeight_isProbWeight (by norm_num) (by norm_num)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r ≤ 1 := (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ (w + 1))).mpr
    (by simp [one_le_pow₀])
  have hc := osss hν T (fun x => bitValue (tribes x))
  have hu : cov ν T.evalR (fun x => bitValue (tribes x)) ≤ Revealment.depth T * (2 * r) := by
    refine hc.trans (le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (show infl ν (fun x => bitValue (tribes x)) i ≤ 2 * r from ?_) (reveal_nonneg hν _ _)) ?_)
    · rw [tribes_infl]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by linarith) (by linarith))
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (Revealment.sum_reveal_le_depth hν T) (by positivity)
  have he := error_add_cov T tribes
  have hm := tribes_miss s w
  have hn (x : ConfigSpace (Grid s w)) : bitValue (!(tribes x)) = 1 - bitValue (tribes x) := by
    cases tribes x <;> norm_num [bitValue]
  simp only [hn, Finset.expect_sub_distrib, Fintype.expect_const] at hm
  change 1 - _ = m at hm
  change _ ≤ _ + cov ν T.evalR _ at he
  rw [← hm, sub_sub_cancel]
  linarith only [he, hu]

-- Freeze all oracle answers outside the varying coordinates. Repeated queries are allowed.
private theorem tree_of_eval {E : Type} (oracle : ConfigSpace E → Word → Bool)
    (hlookup : ∀ u, (∃ e, ∀ a, oracle a u = a e) ∨ ∃ b, ∀ a, oracle a u = b)
    (cap : ℕ) (next : Input → Word) (done_ : Input → Bool) (z : Word) (fuel : ℕ)
    (h : List (Word × Bool)) : ∃ T : DecisionTree E, Revealment.depth T ≤ fuel ∧
      ∀ a, T.eval a = evalOracle cap next done_ (oracle a) z fuel h := by
  induction fuel generalizing h with
  | zero => exact ⟨.leaf (done_ (z, h)), le_rfl, fun _ => rfl⟩
  | succ fuel ih =>
    let u := next (z, h)
    by_cases hu : u.length ≤ cap
    · rcases hlookup u with ⟨e, he⟩ | ⟨b, hb⟩
      · obtain ⟨t, ht, hte⟩ := ih (h ++ [(u, true)])
        obtain ⟨f, hf, hfe⟩ := ih (h ++ [(u, false)])
        refine ⟨.node e t f, by simp only [Revealment.depth]; omega, fun a => ?_⟩
        cases ha : a e <;> simp [evalOracle, ← show next (z, h) = u from rfl, hu,
          DecisionTree.eval, ha, hte, hfe, he a, u] at *
      · obtain ⟨t, ht, hte⟩ := ih (h ++ [(u, b)])
        exact ⟨t, ht.trans (Nat.le_succ _), fun a => by
          simpa only [evalOracle, show (next (z, h)).length ≤ cap from hu, ite_true,
            show oracle a (next (z, h)) = b from hb a] using hte a⟩
    · exact ⟨.leaf (done_ (z, h)), Nat.zero_le _, fun _ => by
        simp only [evalOracle, show ¬ (next (z, h)).length ≤ cap from hu, ite_false,
          DecisionTree.eval]⟩

private noncomputable abbrev law (E : Type) : Measure (ConfigSpace E) :=
  bernoulliProductMeasure (1 / 2) (by norm_num)

private abbrev Outside {E : Type} (e : E ↪ Word) := {u // u ∉ Set.range e}

open Classical in
private noncomputable def splitOracle {E : Type} (e : E ↪ Word) :
    ConfigSpace Word ≃ᵐ ConfigSpace E × ConfigSpace (Outside e) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => Bool) (· ∈ Set.range e)).trans
    ((MeasurableEquiv.piCongrLeft (fun _ => Bool) (Equiv.ofInjective e e.injective).symm).prodCongr
      (MeasurableEquiv.refl _))

private theorem split_preserves {E : Type} (e : E ↪ Word) :
    MeasurePreserving (splitOracle e) (law Word) ((law E).prod (law (Outside e))) := by
  classical
  let p := (· ∈ Set.range e)
  have hs : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => Bool) p)
      (law Word) ((law (Set.range e)).prod (law (Outside e))) :=
    ⟨(MeasurableEquiv.piEquivPiSubtypeProd _ p).measurable,
      Measure.infinitePi_map_piEquivPiSubtypeProd
        (fun _ => bernoulliMeasure (1 / 2) (by norm_num)) p⟩
  have hr : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ => Bool) (Equiv.ofInjective e e.injective).symm)
      (law (Set.range e)) (law E) := ⟨(MeasurableEquiv.piCongrLeft _ _).measurable,
        Measure.infinitePi_map_piCongrLeft (fun _ => bernoulliMeasure (1 / 2) (by norm_num)) _⟩
  exact (hr.prod (MeasurePreserving.id _)).comp hs

private theorem split_fst {E : Type} (e : E ↪ Word) (A : ConfigSpace Word) (i : E) :
    (splitOracle e A).1 i = A (e i) := by
  classical
  change Equiv.piCongrLeft (fun _ => Bool) (Equiv.ofInjective e e.injective).symm
    (fun j => A j.val) i = A (e i)
  simp [Equiv.piCongrLeft_apply]

private theorem assemble_in {E : Type} (e : E ↪ Word) (x : ConfigSpace E)
    (y : ConfigSpace (Outside e)) (i : E) : (splitOracle e).symm (x, y) (e i) = x i := by
  rw [← split_fst e ((splitOracle e).symm (x, y)) i, MeasurableEquiv.apply_symm_apply]

private theorem assemble_out {E : Type} (e : E ↪ Word) (x : ConfigSpace E)
    (y : ConfigSpace (Outside e)) (i : Outside e) : (splitOracle e).symm (x, y) i = y i := by
  have h := congrArg (fun z : ConfigSpace E × ConfigSpace (Outside e) => z.2 i)
    ((splitOracle e).apply_symm_apply (x, y))
  exact h

open scoped ENNReal

private theorem slice_bound {E : Type} (e : E ↪ Word) {G C : Set (ConfigSpace Word)}
    (hG : MeasurableSet G) (hC : MeasurableSet C) {k : ℝ≥0∞} (hk : k ≠ ⊤)
    (hfixed : ∀ x x' y, (splitOracle e).symm (x, y) ∈ C → (splitOracle e).symm (x', y) ∈ C)
    (hbound : ∀ y, law E {x | (splitOracle e).symm (x, y) ∈ G} ≤ k) :
    law Word (G ∩ C) ≤ k * law Word C := by
  classical
  let v := (splitOracle e).symm
  have hv := MeasurePreserving.symm (splitOracle e) (split_preserves e)
  rw [← hv.measure_preimage (hG.inter hC).nullMeasurableSet,
    ← hv.measure_preimage hC.nullMeasurableSet,
    Measure.prod_apply_symm ((hG.inter hC).preimage v.measurable),
    Measure.prod_apply_symm (hC.preimage v.measurable), ← lintegral_const_mul' _ _ hk]
  apply lintegral_mono
  intro y
  change law E {x | v (x, y) ∈ G ∩ C} ≤ k * law E {x | v (x, y) ∈ C}
  by_cases hy : ∃ x, v (x, y) ∈ C
  · obtain ⟨x₀, hx₀⟩ := hy
    have hall (x) := hfixed x₀ x y hx₀
    simpa only [Set.mem_inter_iff, hall, and_true, Set.ofPred_true, measure_univ, mul_one, v]
      using hbound y
  · have hn (x) : v (x, y) ∉ C := fun hx => hy ⟨x, hx⟩
    simp [hn]

private abbrev Seeds (n : ℕ) := (k : Fin (n + 1)) × (Fin k.val → Bool)

private def rowPred (w : ℕ) := 2 ^ (w + 2) - 2

private theorem seeds_card (w : ℕ) : Fintype.card (Seeds (w + 1)) = rowPred w + 1 := by
  have h := geom_sum_mul_add (1 : ℕ) (w + 2)
  simp only [one_add_one_eq_two, mul_one] at h
  simp only [Seeds, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Fin.sum_univ_eq_sum_range, rowPred]
  have h₂ : 2 ≤ 2 ^ (w + 2) := Nat.le_trans (by decide : 2 ≤ 2 ^ 1)
    (Nat.pow_le_pow_right (by decide) (by omega))
  let b := ∑ i ∈ Finset.range (w + 2), (2 : ℕ) ^ i
  change b + 1 = 2 ^ (w + 2) at h
  change b = 2 ^ (w + 2) - 2 + 1
  rw [← h] at h₂ ⊢
  omega

private def seedWord {n : ℕ} (y : Seeds n) : Word := List.ofFn y.2

private theorem seedWord_inj {n : ℕ} : Function.Injective (seedWord (n := n)) := by
  rintro ⟨k, a⟩ ⟨l, b⟩ h
  have hkl : k = l := Fin.ext (by simpa [seedWord] using congrArg List.length h)
  subst l
  exact congrArg (Sigma.mk k) (List.ofFn_injective h)

private noncomputable def seedAt (w : ℕ) (i : Fin (rowPred w + 1)) : Word :=
  seedWord ((Fintype.equivFinOfCardEq (seeds_card w)).symm i)

private theorem seedAt_range (w : ℕ) (y : Word) :
    (∃ i, seedAt w i = y) ↔ y.length ≤ w + 1 := by
  constructor
  · rintro ⟨i, rfl⟩
    simp only [seedAt, seedWord, List.length_ofFn]
    exact Nat.lt_succ_iff.mp (Fin.isLt _)
  · intro hy
    let k : Fin (w + 1 + 1) := ⟨y.length, by omega⟩
    let a : Seeds (w + 1) := ⟨k, y.get⟩
    refine ⟨Fintype.equivFinOfCardEq (seeds_card w) a, ?_⟩
    unfold seedAt
    rw [Equiv.symm_apply_apply]
    exact List.ofFn_get y

private noncomputable def gridAt (w : ℕ) (x : Word) : Grid (rowPred w) w ↪ Word where
  toFun ij := address (bitEncode (x, seedAt w ij.1)) ij.2.val
  inj' := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have he := congrArg undelimit h
    simp only [address, undelimit_delimit, Option.some.injEq, Prod.mk.injEq] at he
    have hw := congrArg (bitDecode (α := Word × Word)) he.1
    simp only [bitDecode_bitEncode, Option.some.injEq, Prod.mk.injEq, true_and] at hw
    have hi := (Fintype.equivFinOfCardEq (seeds_card w)).symm.injective (seedWord_inj hw)
    have hj := congrArg List.length he.2
    exact Prod.ext hi (Fin.ext (by simpa only [List.length_replicate] using hj))

private theorem language_grid {w : ℕ} {x : Word} (hx : x.length = w + 1) (A : Word → Bool) :
    language A x = tribes (fun i => A (gridAt w x i)) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [language, tribes, decide_eq_true_eq, hx]
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨i, rfl⟩ := (seedAt_range w y).mpr hy
    exact ⟨i, funext fun j => h _ j.isLt⟩
  · rintro ⟨i, hi⟩
    exact ⟨seedAt w i, (seedAt_range w _).mp ⟨i, rfl⟩, fun j hj => congrFun hi ⟨j, hj⟩⟩

open Filter Asymptotics
open scoped Topology

private noncomputable def rowProb (w : ℕ) : ℝ := 1 / 2 ^ (w + 1)
private noncomputable def missProb (w : ℕ) : ℝ := (1 - rowProb w) ^ (rowPred w + 1)

private theorem miss_limit : Tendsto missProb atTop (𝓝 (Real.exp (-1) ^ 2)) := by
  let N (w : ℕ) := 2 ^ (w + 1)
  have hN : Tendsto N atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2)).comp (tendsto_add_atTop_nat 1)
  have hbase : Tendsto (fun w => 1 - rowProb w) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hN)
    simpa [rowProb, N, Function.comp_def, one_div] using h
  have hpow : Tendsto (fun w => (1 - rowProb w) ^ N w) atTop (𝓝 (Real.exp (-1))) := by
    simpa [rowProb, N, Function.comp_def, sub_eq_add_neg, div_eq_mul_inv] using
      (Real.tendsto_one_add_div_pow_exp (-1)).comp hN
  have h := (hpow.pow 2).div hbase (by norm_num)
  rw [div_one] at h
  refine h.congr fun w => ?_
  have hex : rowPred w + 1 + 1 = N w * 2 := by
    have := Nat.two_pow_pos (w + 1)
    simp only [rowPred, N, pow_succ (n := w + 1)]
    omega
  have hlt : rowProb w < 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ (w + 1))).mpr
    simp [one_lt_pow₀]
  apply (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mpr
  change ((1 - rowProb w) ^ N w) ^ 2 = (1 - rowProb w) ^ (rowPred w + 1) * (1 - rowProb w)
  rw [← pow_mul, ← hex, pow_succ]

private theorem clock_limit (p : Polynomial ℕ) :
    Tendsto (fun w => ((p.eval (w + 1) : ℕ) : ℝ) * (2 * rowProb w)) atTop (𝓝 0) := by
  have h := p.isLittleO_eval_natCast_const_pow (r := 2) one_lt_two
  have h' := (h.tendsto_div_nhds_zero.comp (tendsto_add_atTop_nat 1)).mul_const 2
  simpa [rowProb, Function.comp_def, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h'

private noncomputable def margin : ℝ := Real.exp (-1) ^ 2 * (1 - Real.exp (-1) ^ 2) / 2

private theorem margin_pos : 0 < margin := by
  have h : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h' := pow_lt_one₀ (Real.exp_pos (-1)).le h (by decide : 2 ≠ 0)
  exact div_pos (mul_pos (sq_pos_of_pos (Real.exp_pos _)) (sub_pos.mpr h')) (by norm_num)

private theorem eventually_tree_error (p : Polynomial ℕ) : ∀ᶠ w in atTop,
    ∀ T : DecisionTree (Grid (rowPred w) w), Revealment.depth T ≤ p.eval (w + 1) →
      margin ≤ 𝔼 x, if T.eval x ≠ tribes x then (1 : ℝ) else 0 := by
  have h := (miss_limit.mul (tendsto_const_nhds (x := (1 : ℝ)) |>.sub miss_limit)).sub
    (clock_limit p)
  have hlt : margin < Real.exp (-1) ^ 2 * (1 - Real.exp (-1) ^ 2) - 0 := by
    have hh := margin_pos
    unfold margin at hh ⊢
    linarith
  filter_upwards [h.eventually_const_lt hlt] with w hw
  intro T ht
  have hb := tree_error T
  change missProb w * (1 - missProb w) - _ ≤ _ at hb
  have hd : (Revealment.depth T : ℝ) ≤ ((p.eval (w + 1) : ℕ) : ℝ) := by exact_mod_cast ht
  exact hw.le.trans ((sub_le_sub_left (mul_le_mul_of_nonneg_right hd
    (show 0 ≤ 2 * rowProb w by dsimp [rowProb]; positivity)) _).trans hb)

private theorem real_event {E : Type} [Fintype E] [DecidableEq E] (S : Set (ConfigSpace E))
    [DecidablePred (· ∈ S)] : (law E).real S = 𝔼 x, if x ∈ S then (1 : ℝ) else 0 := by
  rw [← integral_indicator_one (MeasurableSet.of_discrete : MeasurableSet S)]
  change (∫ x, S.indicator 1 x ∂(bernoulliProductMeasure (1 / 2) _)) = _
  rw [← expect_bernoulliWeight_eq_integral]
  simpa [Set.indicator, one_div] using fairExpect (E := E) (S.indicator (1 : ConfigSpace E → ℝ))

private abbrev correct (p q : Polynomial ℕ) (next : Input → Word) (done_ : Input → Bool) :
    Set (ConfigSpace Word) := {A | ∀ x, language A x = evalOracle (q.eval x.length) next done_ A x
      (p.eval x.length) []}

private theorem measurable_eval (cap : ℕ) (next : Input → Word) (done_ : Input → Bool)
    (z : Word) (fuel : ℕ) (h : List (Word × Bool)) :
    Measurable (fun (A : ConfigSpace Word) => evalOracle cap next done_ A z fuel h) := by
  induction fuel generalizing h with
  | zero => exact measurable_const
  | succ k ih =>
    let u := next (z, h)
    by_cases hu : u.length ≤ cap
    · let run (b : Bool) (A : ConfigSpace Word) := evalOracle cap next done_ A z k (h ++ [(u, b)])
      have he (A : ConfigSpace Word) : evalOracle cap next done_ A z (k + 1) h =
          if A u then run true A else run false A := by
        cases ha : A u <;> simp [evalOracle, ← show u = next (z, h) from rfl, hu, ha, run]
      simp_rw [he]
      exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply u) measurable_const)
        (ih _) (ih _)
    · simpa only [evalOracle, show ¬(next (z, h)).length ≤ cap from hu, ite_false] using
        (measurable_const : Measurable (fun _ : ConfigSpace Word => done_ (z, h)))

private theorem measurable_correct (p q : Polynomial ℕ) (next : Input → Word)
    (done_ : Input → Bool) : MeasurableSet (correct p q next done_) := by
  unfold correct
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro x
  apply measurableSet_eq_fun _ (measurable_eval ..)
  apply measurable_to_bool
  change MeasurableSet {A | language A x = true}
  simp only [language, decide_eq_true_eq, Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro w
  by_cases hw : w.length ≤ x.length
  · simp only [hw, true_and, Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    apply MeasurableSet.iInter
    intro _
    exact measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  · simp [hw]

private theorem margin_le_one : margin ≤ 1 := by
  unfold margin
  nlinarith [sq_nonneg (Real.exp (-1) ^ 2 - 1 / 2)]

private theorem fibre_bound (p q : Polynomial ℕ) (next : Input → Word) (done_ : Input → Bool)
    {w : ℕ} (htree : ∀ T : DecisionTree (Grid (rowPred w) w),
      Revealment.depth T ≤ p.eval (w + 1) →
        margin ≤ 𝔼 a, if T.eval a ≠ tribes a then (1 : ℝ) else 0)
    {x : Word} (hx : x.length = w + 1) (y : ConfigSpace (Outside (gridAt w x))) :
    let e := gridAt w x
    law _ {a | (splitOracle e).symm (a, y) ∈ correct p q next done_} ≤
      ENNReal.ofReal (1 - margin) := by
  classical
  intro e
  let O (a : ConfigSpace (Grid (rowPred w) w)) := (splitOracle e).symm (a, y)
  have hget (u : Word) : (∃ i, ∀ a, O a u = a i) ∨ ∃ b, ∀ a, O a u = b := by
    by_cases hu : u ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hu
      exact Or.inl ⟨i, fun a => assemble_in e a y i⟩
    · exact Or.inr ⟨y ⟨u, hu⟩, fun a => assemble_out e a y ⟨u, hu⟩⟩
  obtain ⟨T, hdepth, hrun⟩ := tree_of_eval O hget (q.eval x.length) next done_ x
    (p.eval x.length) []
  let bad := {a | T.eval a ≠ tribes a}
  have hbad : margin ≤ (law _).real bad := by
    rw [real_event]
    exact htree T (hx ▸ hdepth)
  have hs : {a | O a ∈ correct p q next done_} ⊆ badᶜ := by
    intro a ha
    have hlang := language_grid hx (O a)
    change language (O a) x = tribes (fun i => (splitOracle e).symm (a, y) (e i)) at hlang
    simp only [assemble_in] at hlang
    exact not_not_intro ((hrun a).trans ((ha x).symm.trans hlang))
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (sub_nonneg.mpr margin_le_one)).mpr
  refine (measureReal_mono hs).trans ?_
  rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  linarith

private theorem cylinder_bound (p q : Polynomial ℕ) (next : Input → Word) (done_ : Input → Bool)
    (s : Finset Word) (S : Set (s → Bool)) (hS : MeasurableSet S) :
    law Word (correct p q next done_ ∩ cylinder s S) ≤
      ENNReal.ofReal (1 - margin) * law Word (cylinder s S) := by
  classical
  obtain ⟨w, hw, ht⟩ :=
    ((eventually_ge_atTop (s.sup List.length)).and (eventually_tree_error p)).exists
  let x := List.replicate (w + 1) false
  have hx : x.length = w + 1 := List.length_replicate
  let e := gridAt w x
  have hfresh (i : s) : (i : Word) ∉ Set.range e := by
    rintro ⟨j, hj⟩
    have hl := (Finset.le_sup (f := List.length) i.property).trans hw
    rw [← hj] at hl
    change (delimit (delimit (bitEncode x) ++ bitEncode (seedAt w j.1)) ++
      List.replicate j.2.val true).length ≤ w at hl
    simp only [List.length_append, length_delimit,
      Cslib.Complexity.DenseSAT.Converter.length_bitEncode_list, List.length_replicate, hx] at hl
    omega
  apply slice_bound e (measurable_correct ..) (MeasurableSet.cylinder _ hS) ENNReal.ofReal_ne_top
  · intro a a' y h
    apply h |> Eq.mp ?_
    change (s.restrict ((splitOracle e).symm (a, y)) ∈ S) =
      (s.restrict ((splitOracle e).symm (a', y)) ∈ S)
    congr 1
    funext i
    exact (assemble_out e a y ⟨_, hfresh i⟩).trans (assemble_out e a' y ⟨_, hfresh i⟩).symm
  · exact fibre_bound p q next done_ ht hx

open scoped symmDiff

private theorem correct_null (p q : Polynomial ℕ) (next : Input → Word) (done_ : Input → Bool) :
    law Word (correct p q next done_) = 0 := by
  let G := correct p q next done_
  let μ := law Word
  change μ G = 0
  by_contra hpos
  have ha : 0 < μ.real G := ENNReal.toReal_pos hpos (measure_ne_top _ _)
  let ε := margin * μ.real G / 4
  have hε : 0 < ε := div_pos (mul_pos margin_pos ha) (by norm_num)
  obtain ⟨C, hC, hδ⟩ := FK.exists_cylinder_symmDiff_lt _ _ (measurable_correct p q next done_)
    (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders _).mp hC
  let C : Set (ConfigSpace Word) := cylinder s S
  change μ (C ∆ G) < ENNReal.ofReal ε at hδ
  have hd : μ.real (C ∆ G) < ε := by
    simpa only [Measure.real, ENNReal.toReal_ofReal hε.le] using
      (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hδ)
  have hg : μ.real G ≤ μ.real (G ∩ C) + μ.real (C ∆ G) :=
    (measureReal_mono (μ := μ) (show G ⊆ (G ∩ C) ∪ (C ∆ G) by
      intro a; simp [Set.mem_symmDiff]; tauto)).trans (measureReal_union_le _ _)
  have hc : μ.real C ≤ μ.real G + μ.real (C ∆ G) :=
    (measureReal_mono (μ := μ) (show C ⊆ G ∪ (C ∆ G) by intro a; simp; tauto)).trans
      (measureReal_union_le _ _)
  have h := cylinder_bound p q next done_ s S hS
  have hreal : μ.real (G ∩ C) ≤ (1 - margin) * μ.real C := by
    simpa only [Measure.real, μ, G, C, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr margin_le_one)] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h
  have hb := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr margin_le_one)
  have hm := mul_nonneg (measureReal_nonneg (μ := μ) (s := C ∆ G)) margin_pos.le
  dsimp only [ε] at hd
  nlinarith only [ha, hd, hg, hreal, hb, hm, mul_pos margin_pos ha]

open scoped MetaMathlibExt.Complexity.KeyTheorems.BakerGillSolovay

public section

/-- **Bennett–Gill random-oracle separation.** For a uniformly random oracle
$A \subseteq \{0,1\}^*$, $\mathrm{P}^A \ne \mathrm{NP}^A$ with probability one.
An oracle is its Boolean membership function on finite bitstrings; its law is
the product of independent fair Boolean measures, and probability one means
almost everywhere for this product measure.

Source: C. H. Bennett and J. Gill, "Relative to a random oracle A,
P^A ≠ NP^A ≠ coNP^A with probability 1", *SIAM Journal on Computing*
10(1):96–113 (1981), Theorem 1, https://doi.org/10.1137/0210008. -/
theorem bennett_gill :
    ∀ᵐ (A : List Bool → Bool) ∂(Measure.infinitePi
      (fun _ : List Bool =>
        ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num⟩)),
      PWithOracle A ≠ NPWithOracle A := by
  let clockCountable : Countable (Polynomial ℕ) := Function.Injective.countable
    (AddMonoidAlgebra.coeff_injective (R := ℕ) (M := ℕ))
  have h : ∀ᵐ A ∂law Word, ∀ p q : Polynomial ℕ,
      ∀ next : {f : Input → Word // IsPolyTime f}, ∀ done_ : {f : Input → Bool // IsPolyTime f},
      A ∉ correct p q next.1 done_.1 := by
    simp only [ae_all_iff]
    intro p q next done_
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using correct_null p q next.1 done_.1
  filter_upwards [h] with A hA
  intro heq
  have hm := language_mem A
  rw [← heq] at hm
  obtain ⟨p, q, next, done_, hn, hd, hspec⟩ := hm
  exact hA p q ⟨next, hn⟩ ⟨done_, hd⟩ fun x => Bool.eq_iff_iff.mpr (hspec x)

end

end Cslib.BennettGillWanted
