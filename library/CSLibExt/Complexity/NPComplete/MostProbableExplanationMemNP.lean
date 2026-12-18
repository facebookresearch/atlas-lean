/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MostProbableExplanationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# MOST PROBABLE EXPLANATION (D-MPE) in Bayesian networks belongs to NP

A certificate for an instance `i = (d, nodes, ev, ((p⁺, p⁻), q))` is a list `xs : List ℕ` of
length `nodes.length`, listing the assigned value `xs[k] < d` for each variable `k`. Its canonical
bitstring encoding has length at most `3 (|x| + 1)²` on any encoding `x` of `i`.

The check `check i xs` verifies:
* well-formedness of the instance (`0 < d`, `0 < q`, distinct valid evidence variables, and for
  each node `k`, distinct parents below `k`, distinct parent-value keys, `v.2.length = d ^ |U|`,
  and each row giving a valid probability distribution on `{0, …, d - 1}` whose fractions sum to
  `1`);
* validity of the certificate (`xs.length = nodes.length`, every entry below `d`, and agreement
  with every evidence pair `(e.1, e.2)`);
* strict threshold inequality: accumulating the exact numerator and denominator products
  `(A, B) = (∏ aₖ, ∏ bₖ)` along the nodes, `p⁺ * B < A * q + p⁻ * B`, which is equivalent to
  `((p⁺ - p⁻) / q : ℝ) < A / B`.

For `IsDistribution`, the rational sum `∑ aⱼ / bⱼ = 1` is tested in exact natural-number
arithmetic by accumulating `(S, D)` from `(1, 1)` via `(S, D) ↦ (S * bⱼ + aⱼ * D, D * bⱼ)` and
checking `S = D + D`. For `v.2.length = d ^ |U|`, the power is accumulated capped at `v.2.length`.

On raw bit strings, binary addition, binary multiplication, duplicate-freeness, linear search, and
the four problem-specific loops are built without writing a Turing machine from
`Cslib.Complexity.PolynomialEncoding.FrameLoop`, `StreamScan`, and
`MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate`. The bounded-growth `guard` combinator is
adapted from `CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership`, and the overall
raw-verifier assembly follows `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.

## Main results

* `MetaMathlibExt.Complexity.NPComplete.MostProbableExplanation.mostProbableExplanation_mem_NP`:
  MOST PROBABLE EXPLANATION (D-MPE) in Bayesian networks belongs to NP.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.MostProbableExplanation

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.MachineLearning.GraphicalModels
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyLengthLe)
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat encodeNat_eq_cons)

/-! ### The check on decoded instances -/

namespace Verification

-- The certificate: a value in `{0, …, d - 1}` for each node of the network.
abbrev Certificate := List ℕ

-- Starting at `(1, 1)` with every `bⱼ` positive,
-- accumulate `S / D = 1 + ∑ aⱼ / bⱼ` in exact natural-number arithmetic.
@[expose] def sumSD : List (ℕ × ℕ) → ℕ × ℕ → ℕ × ℕ
  | [], p => p
  | q :: qs, (S, D) => sumSD qs (S * q.2 + q.1 * D, D * q.2)

private theorem sumSD_spec : ∀ (θ : List (ℕ × ℕ)) (S D : ℕ), 0 < D → (∀ q ∈ θ, 0 < q.2) →
    0 < (sumSD θ (S, D)).2 ∧
      ((sumSD θ (S, D)).1 : ℚ) / (sumSD θ (S, D)).2 =
        (S : ℚ) / D + (θ.map fun q => (q.1 : ℚ) / q.2).sum
  | [], S, D, hD, _ => by simp [sumSD, hD]
  | q :: qs, S, D, hD, hq => by
    have hq0 : 0 < q.2 := hq q (by simp)
    have hDb : 0 < D * q.2 := Nat.mul_pos hD hq0
    obtain ⟨hpos, hsum⟩ := sumSD_spec qs (S * q.2 + q.1 * D) (D * q.2) hDb
      (fun r hr => hq r (by simp [hr]))
    refine ⟨hpos, ?_⟩
    simp only [sumSD, List.map_cons, List.sum_cons] at hsum ⊢
    rw [hsum, ← add_assoc]
    congr 1
    have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have hqq : (q.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq0.ne'
    field_simp
    push_cast
    ring

@[expose] def isDistBool (d : ℕ) (θ : List (ℕ × ℕ)) : Bool :=
  decide (θ.length = d) &&
    θ.all (fun q => decide (0 < q.2) && decide (q.1 ≤ q.2)) &&
    let p := sumSD θ (1, 1)
    decide (p.1 = p.2 + p.2)

private theorem isDistBool_eq_true (d : ℕ) (θ : List (ℕ × ℕ)) :
    isDistBool d θ = true ↔ IsDistribution d θ := by
  simp only [isDistBool, IsDistribution, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨hlen, hq⟩, hsd⟩
    refine ⟨hlen, hq, ?_⟩
    obtain ⟨hpos, hsum⟩ := sumSD_spec θ 1 1 Nat.one_pos (fun q hm => (hq q hm).1)
    have hp2 : ((sumSD θ (1, 1)).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    have hrat : ((sumSD θ (1, 1)).1 : ℚ) / (sumSD θ (1, 1)).2 = 2 := by
      rw [hsd]
      push_cast
      field_simp
      ring
    linarith [hsum, hrat]
  · rintro ⟨hlen, hq, hsum1⟩
    refine ⟨⟨hlen, hq⟩, ?_⟩
    obtain ⟨hpos, hsum⟩ := sumSD_spec θ 1 1 Nat.one_pos (fun q hm => (hq q hm).1)
    rw [hsum1] at hsum
    have hp2 : ((sumSD θ (1, 1)).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    have hrat : ((sumSD θ (1, 1)).1 : ℚ) = ((sumSD θ (1, 1)).2 + (sumSD θ (1, 1)).2 : ℕ) := by
      push_cast
      have h2 : ((sumSD θ (1, 1)).1 : ℚ) / (sumSD θ (1, 1)).2 = 2 := by linarith
      have := (div_eq_iff hp2).mp h2
      linarith
    exact Nat.cast_injective hrat

-- Pairwise distinctness with respect to an equality test `eq`.
@[expose] def nodupBool {α : Type} (eq : α → α → Bool) : List α → Bool
  | [] => true
  | a :: l => l.all (fun b => !eq a b) && nodupBool eq l

private theorem nodupBool_eq_true {α β : Type} [DecidableEq β] (f : α → β)
    (eq : α → α → Bool) (heq : ∀ a b, eq a b = decide (f a = f b)) :
    ∀ l : List α, nodupBool eq l = true ↔ (l.map f).Nodup
  | [] => by simp [nodupBool]
  | a :: l => by
    simp only [nodupBool, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      heq, decide_eq_false_iff_not, nodupBool_eq_true f eq heq l,
      List.map_cons, List.nodup_cons, List.mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun ⟨b, hb, hfa⟩ => h1 b hb hfa.symm, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun b hb hfa => h1 ⟨b, hb, hfa.symm⟩, h2⟩

-- For `0 < d` and `acc ≤ L`, compute `acc * d ^ ps.length` if it is at most `L`, and `0` otherwise.
@[expose] def powCap (d L : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | _ :: ps, acc =>
    let prod := acc * d
    powCap d L ps (if prod ≤ L then prod else 0)

private theorem powCap_zero (d L : ℕ) : ∀ ps : List ℕ, powCap d L ps 0 = 0
  | [] => rfl
  | _ :: ps => by simp [powCap, powCap_zero d L ps]

private theorem powCap_spec (d L : ℕ) (hd : 0 < d) :
    ∀ (ps : List ℕ) (acc : ℕ), acc ≤ L →
      powCap d L ps acc = if acc * d ^ ps.length ≤ L then acc * d ^ ps.length else 0
  | [], acc, hacc => by simp [powCap, hacc]
  | _ :: ps, acc, _ => by
    simp only [powCap, List.length_cons, pow_succ', ← mul_assoc]
    by_cases h : acc * d ≤ L
    · rw [ite_eq_left h]
      exact powCap_spec d L hd ps (acc * d) h
    · rw [ite_eq_right h, powCap_zero]
      have h1 : 1 ≤ d ^ ps.length := Nat.one_le_pow _ _ hd
      have hlt : L < acc * d * d ^ ps.length := by
        have := Nat.mul_le_mul_left (acc * d) h1
        omega
      rw [ite_eq_right (not_le.mpr hlt)]

private theorem powCap_eq_iff (d L : ℕ) (hd : 0 < d) (ps : List ℕ) :
    (0 < L ∧ powCap d L ps 1 = L) ↔ L = d ^ ps.length := by
  by_cases hL : 0 < L
  · rw [powCap_spec d L hd ps 1 hL, Nat.one_mul]
    by_cases hle : d ^ ps.length ≤ L
    · rw [ite_eq_left hle]
      exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨hL, h.symm⟩⟩
    · rw [ite_eq_right hle]
      have hne : 0 ≠ L := hL.ne
      have hne' : L ≠ d ^ ps.length := by omega
      simp [hne, hne']
  · have h0 : L = 0 := by omega
    subst h0
    have hp : 0 < d ^ ps.length := Nat.pow_pos hd
    simp [hp.ne]

@[expose] def isNodeBool (d k : ℕ) (v : Node) : Bool :=
  nodupBool (fun a b => decide (a = b)) v.1 &&
    v.1.all (fun j => decide (j < k)) &&
    nodupBool (fun r₁ r₂ => decide (r₁.1 = r₂.1)) v.2 &&
    decide (0 < v.2.length) &&
    decide (powCap d v.2.length v.1 1 = v.2.length) &&
    v.2.all fun row =>
      decide (row.1.length = v.1.length) &&
      row.1.all (fun a => decide (a < d)) &&
      isDistBool d row.2

private theorem isNodeBool_eq_true {d k : ℕ} (hd : 0 < d) (v : Node) :
    isNodeBool d k v = true ↔ IsNode d k v := by
  have hnd1 : nodupBool (fun a b => decide (a = b)) v.1 = true ↔ v.1.Nodup := by
    simpa using nodupBool_eq_true id (fun a b => decide (a = b)) (fun _ _ => rfl) v.1
  simp only [isNodeBool, IsNode, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    hnd1, nodupBool_eq_true Prod.fst _ (fun _ _ => rfl), isDistBool_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨h1, h2, h3, (powCap_eq_iff d v.2.length hd v.1).mp ⟨h4, h5⟩,
      fun row hrow => ⟨(h6 row hrow).1.1, (h6 row hrow).1.2, (h6 row hrow).2⟩⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have ⟨hpos, hcap⟩ := (powCap_eq_iff d v.2.length hd v.1).mpr h4
    exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hpos⟩, hcap⟩,
      fun row hrow => ⟨⟨(h5 row hrow).1, (h5 row hrow).2.1⟩, (h5 row hrow).2.2⟩⟩

@[expose] def nodesOkBool (d : ℕ) : ℕ → List Node → Bool
  | _, [] => true
  | k, v :: vs => isNodeBool d k v && nodesOkBool d (k + 1) vs

private theorem nodesOkBool_eq_true (d : ℕ) (hd : 0 < d) :
    ∀ (k : ℕ) (vs : List Node),
      nodesOkBool d k vs = true ↔ ∀ j (hj : j < vs.length), IsNode d (k + j) vs[j]
  | _, [] => by simp [nodesOkBool]
  | k, v :: vs => by
    simp only [nodesOkBool, Bool.and_eq_true, isNodeBool_eq_true hd,
      nodesOkBool_eq_true d hd (k + 1) vs]
    constructor
    · rintro ⟨hv, hvs⟩ j hj
      cases j with
      | zero => simpa using hv
      | succ j =>
        have := hvs j (Nat.lt_of_succ_lt_succ hj)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
    · intro h
      refine ⟨by simpa using h 0 (Nat.zero_lt_succ _), fun j hj => ?_⟩
      have := h (j + 1) (Nat.succ_lt_succ hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

@[expose] def rowMatches (xs parents : List ℕ) (row : List ℕ × List (ℕ × ℕ)) : Bool :=
  decide (parents.length = row.1.length) &&
    (parents.zip row.1).all fun p => decide (xs.getD p.1 0 = p.2)

private theorem rowMatches_eq_true_iff (xs parents : List ℕ) (row : List ℕ × List (ℕ × ℕ)) :
    rowMatches xs parents row = true ↔ row.1 = parents.map (fun j => xs.getD j 0) := by
  simp only [rowMatches, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hlen, hall⟩
    refine List.ext_getElem (by simp [hlen]) fun m hm1 hm2 => ?_
    have hm : m < (parents.zip row.1).length := by simp [hlen, hm1]
    have hmem : (parents[m]'(by omega), row.1[m]'hm1) ∈ parents.zip row.1 := by
      have := List.getElem_mem hm
      simpa [List.getElem_zip] using this
    simpa using (hall _ hmem).symm
  · intro heq
    refine ⟨by simp [heq], fun p hp => ?_⟩
    rw [heq] at hp
    obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp hp
    simp only [List.length_zip, List.length_map, min_self] at hm
    simp only [List.getElem_zip, List.getElem_map] at hget
    rw [← hget]

@[expose] def findRow (xs parents : List ℕ) :
    List (List ℕ × List (ℕ × ℕ)) → List ℕ × List (ℕ × ℕ)
  | [] => ([], [])
  | r :: rs => if rowMatches xs parents r then r else findRow xs parents rs

private theorem findRow_spec_aux (xs parents : List ℕ) :
    ∀ rs : List (List ℕ × List (ℕ × ℕ)),
      (∃ r ∈ rs, rowMatches xs parents r = true) →
        findRow xs parents rs ∈ rs ∧ rowMatches xs parents (findRow xs parents rs) = true
  | [], ⟨_, h, _⟩ => by simp at h
  | r :: rs, hex => by
    simp only [findRow]
    by_cases hr : rowMatches xs parents r = true
    · simp [hr]
    · simp only [hr, Bool.false_eq_true, ↓reduceIte]
      have hex' : ∃ r' ∈ rs, rowMatches xs parents r' = true := by
        obtain ⟨r', hr', hm⟩ := hex
        rcases List.mem_cons.mp hr' with rfl | hr'
        · exact absurd hm hr
        · exact ⟨r', hr', hm⟩
      obtain ⟨h1, h2⟩ := findRow_spec_aux xs parents rs hex'
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩

@[expose] def jointProd (xs : List ℕ) : List Node → List ℕ → ℕ × ℕ → ℕ × ℕ
  | [], _, p => p
  | _, [], p => p
  | v :: vs, xk :: xks, (A, B) =>
    let row := findRow xs v.1 v.2
    let frac := row.2.getD xk (0, 0)
    jointProd xs vs xks (A * frac.1, B * frac.2)

@[expose] def check (i : MostProbableExplanationInstance) (xs : Certificate) : Bool :=
  decide (0 < i.1) &&
    nodesOkBool i.1 0 i.2.1 &&
    nodupBool (fun e₁ e₂ => decide (e₁.1 = e₂.1)) i.2.2.1 &&
    i.2.2.1.all (fun e => decide (e.1 < i.2.1.length) && decide (e.2 < i.1)) &&
    decide (0 < i.2.2.2.2) &&
    decide (xs.length = i.2.1.length) &&
    xs.all (fun a => decide (a < i.1)) &&
    i.2.2.1.all (fun e => decide (xs.getD e.1 0 = e.2)) &&
    let ab := jointProd xs i.2.1 xs (1, 1)
    decide (i.2.2.2.1.1 * ab.2 < ab.1 * i.2.2.2.2 + i.2.2.2.1.2 * ab.2)

end Verification

open Verification

/-! ### Equivalence with Bayesian-network feasibility -/

/-- A well-formed node's table has a row for every parent instantiation over `{0, …, d - 1}`. -/
private theorem exists_row_of_isNode {d k : ℕ} {v : Node} (hv : IsNode d k v)
    {u : List ℕ} (hlen : u.length = v.1.length) (hbound : ∀ a ∈ u, a < d) :
    ∃ row ∈ v.2, row.1 = u := by
  classical
  let m := v.1.length
  let toList : (Fin m → Fin d) → List ℕ := fun f => List.ofFn fun j => (f j : ℕ)
  have hinj : Function.Injective toList := by
    intro f g hfg
    funext j
    have hget := congrArg (fun l => l[j.1]?) hfg
    simp only [toList, List.getElem?_ofFn, j.2, ↓reduceDIte, Option.some.injEq] at hget
    exact Fin.ext hget
  let S : Finset (Fin m → Fin d) := Finset.univ.filter fun f => toList f ∈ v.2.map Prod.fst
  have himg : S.image toList = (v.2.map Prod.fst).toFinset := by
    ext l
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset]
    constructor
    · rintro ⟨f, hf, rfl⟩; exact hf
    · intro hl
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hl
      have hr := hv.2.2.2.2 row hrow
      refine ⟨fun j => ⟨row.1[j.1]'(by rw [hr.1]; exact j.2), hr.2.1 _ (List.getElem_mem _)⟩,
        ?_, ?_⟩
      · have he : toList (fun j => ⟨row.1[j.1]'(by rw [hr.1]; exact j.2),
            hr.2.1 _ (List.getElem_mem _)⟩) = row.1 :=
          List.ext_getElem (by simp [toList, hr.1, m]) (by intro t ht1 ht2; simp [toList])
        rw [he]
        exact List.mem_map_of_mem hrow
      · exact List.ext_getElem (by simp [toList, hr.1, m]) (by intro t ht1 ht2; simp [toList])
  have hcard : S.card = Fintype.card (Fin m → Fin d) := by
    rw [← Finset.card_image_of_injective S hinj, himg, List.toFinset_card_of_nodup hv.2.2.1,
      List.length_map, hv.2.2.2.1, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have huniv : S = Finset.univ := Finset.eq_univ_of_card S hcard
  let fu : Fin m → Fin d :=
    fun j => ⟨u[j.1]'(by rw [hlen]; exact j.2), hbound _ (List.getElem_mem _)⟩
  have hfu : fu ∈ S := by rw [huniv]; exact Finset.mem_univ fu
  have hmem : toList fu ∈ v.2.map Prod.fst := (Finset.mem_filter.mp hfu).2
  have heq : toList fu = u :=
    List.ext_getElem (by simp [toList, hlen, m]) (by intro t ht1 ht2; simp [toList, fu])
  rw [heq] at hmem
  exact List.mem_map.mp hmem

private theorem sum_distribution_real {d : ℕ} {θ : List (ℕ × ℕ)} (h : IsDistribution d θ) :
    ∑ a : Fin d, ((θ.getD a (0, 1)).1 : ℝ) / (θ.getD a (0, 1)).2 = 1 := by
  have hrat : (θ.map fun q => (q.1 : ℝ) / q.2).sum = 1 := by
    have := congrArg ((↑) : ℚ → ℝ) h.2.2
    simpa [List.map_map, Function.comp_def] using this
  rw [← hrat]
  have hlist : List.ofFn (fun a : Fin d => ((θ.getD a (0, 1)).1 : ℝ) / (θ.getD a (0, 1)).2) =
      θ.map (fun q => (q.1 : ℝ) / q.2) := by
    refine List.ext_getElem (by simp [h.1]) fun m hm1 hm2 => ?_
    have hm' : m < θ.length := by simpa [h.1] using hm1
    simp only [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem _ _ hm']
  rw [← hlist, List.sum_ofFn]

/-- Every well-formed instance is encoded by a Bayesian network. -/
private theorem exists_bayesNet_encodes {i : MostProbableExplanationInstance}
    (hw : WellFormed i) : ∃ b : BayesNet (Fin i.1) i.2.1.length, Encodes i b := by
  classical
  let pa : (k : Fin i.2.1.length) → Finset (Fin k) :=
    fun k => Finset.univ.filter fun j : Fin k => (j : ℕ) ∈ (i.2.1[k]).1
  let keyOf : (k : Fin i.2.1.length) → (pa k → Fin i.1) → List ℕ := fun k y =>
    (i.2.1[k]).1.attach.map fun j : {a // a ∈ (i.2.1[k]).1} =>
      let hj : j.1 < k := (hw.2.1 k k.2).2.1 j.1 j.2
      (y ⟨⟨j.1, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩ : ℕ)
  have rowEx : ∀ (k : Fin i.2.1.length) (y : pa k → Fin i.1),
      ∃ row ∈ (i.2.1[k]).2, row.1 = keyOf k y := fun k y => by
    apply exists_row_of_isNode (hw.2.1 k k.2)
    · simp [keyOf]
    · intro a ha
      simp only [keyOf, List.mem_map, List.mem_attach, true_and, Subtype.exists] at ha
      obtain ⟨j, hj, rfl⟩ := ha
      exact (y _).2
  let cpt : (k : Fin i.2.1.length) → (pa k → Fin i.1) → Convexity.StdSimplex ℝ (Fin i.1) :=
    fun k y =>
      let row := Classical.choose (rowEx k y)
      have hrow : row ∈ (i.2.1[k]).2 := (Classical.choose_spec (rowEx k y)).1
      have hdist : IsDistribution i.1 row.2 := ((hw.2.1 k k.2).2.2.2.2 row hrow).2.2
      { weights := Finsupp.equivFunOnFinite.symm fun a =>
          ((row.2.getD a (0, 1)).1 : ℝ) / (row.2.getD a (0, 1)).2
        nonneg := fun a => by
          simpa using div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        total := by
          rw [Finsupp.sum_fintype _ _ fun _ => rfl]
          simpa using sum_distribution_real hdist }
  refine ⟨⟨pa, cpt⟩, fun k => ⟨fun j => by simp [pa], ?_⟩⟩
  intro row hrow y hy v
  have hk := hw.2.1 k k.2
  have hlen : row.1.length = (i.2.1[k]).1.length := (hk.2.2.2.2 row hrow).1
  have hrow_key : row.1 = keyOf k y := by
    refine List.ext_getElem (by simp [keyOf, hlen]) fun m hm1 hm2 => ?_
    have hm : m < (i.2.1[k]).1.length := by omega
    let jval := (i.2.1[k]).1[m]
    have hjmem : jval ∈ (i.2.1[k]).1 := List.getElem_mem hm
    have hjlt : jval < k := hk.2.1 jval hjmem
    let jf : pa k := ⟨⟨jval, hjlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjmem⟩⟩
    obtain ⟨m', hm1', hm2'⟩ := hy jf
    have hm' : m' < (i.2.1[k]).1.length := by
      cases hlt : decide (m' < (i.2.1[k]).1.length)
      · have hge : (i.2.1[k]).1.length ≤ m' := by simp at hlt; omega
        rw [List.getElem?_eq_none hge] at hm1'
        cases hm1'
      · exact of_decide_eq_true hlt
    have heq : (i.2.1[k]).1[m'] = (i.2.1[k]).1[m] := by
      rw [List.getElem?_eq_getElem hm'] at hm1'
      exact Option.some.inj hm1'
    have hmeq : m' = m := (List.Nodup.getElem_inj_iff hk.1).mp heq
    subst hmeq
    rw [List.getElem?_eq_getElem hm1] at hm2'
    have hval := Option.some.inj hm2'
    simp only [keyOf, List.getElem_map, List.getElem_attach]
    exact hval
  have hchosen := Classical.choose_spec (rowEx k y)
  have hsame : row = Classical.choose (rowEx k y) := by
    have hnodup := hk.2.2.1
    obtain ⟨m1, hm1, h1⟩ := List.mem_iff_getElem.mp hrow
    obtain ⟨m2, hm2, h2⟩ := List.mem_iff_getElem.mp hchosen.1
    have hfst : ((i.2.1[k]).2.map Prod.fst)[m1]'(by simpa using hm1) =
        ((i.2.1[k]).2.map Prod.fst)[m2]'(by simpa using hm2) := by
      simp only [List.getElem_map, h1, h2, hrow_key, hchosen.2]
    have hm : m1 = m2 := (List.Nodup.getElem_inj_iff hnodup).mp hfst
    subst hm
    rw [← h1, ← h2]
  simp [cpt, hsame]

private theorem jointProd_step (xs : List ℕ) :
    ∀ (vs : List Node) (xks : List ℕ) (A B : ℕ),
      vs.length = xks.length →
        let p := jointProd xs vs xks (A, B)
        p.1 = A * (List.ofFn fun j : Fin vs.length =>
          ((findRow xs vs[j].1 vs[j].2).2.getD (xks.getD j 0) (0, 0)).1).prod ∧
        p.2 = B * (List.ofFn fun j : Fin vs.length =>
          ((findRow xs vs[j].1 vs[j].2).2.getD (xks.getD j 0) (0, 0)).2).prod
  | [], [], A, B, _ => by simp [jointProd]
  | v :: vs, xk :: xks, A, B, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    obtain ⟨h1, h2⟩ := jointProd_step xs vs xks
      (A * ((findRow xs v.1 v.2).2.getD xk (0, 0)).1)
      (B * ((findRow xs v.1 v.2).2.getD xk (0, 0)).2) hlen
    simp only [jointProd, List.ofFn_succ, List.prod_cons, Fin.getElem_fin, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      List.getD_cons_zero, List.getD_cons_succ]
    exact ⟨by rw [h1, Nat.mul_assoc]; rfl, by rw [h2, Nat.mul_assoc]; rfl⟩

private theorem jointProd_eq_joint {i : MostProbableExplanationInstance}
    (hw : WellFormed i) [Nonempty (Fin i.1)] {b : BayesNet (Fin i.1) i.2.1.length}
    (hb : Encodes i b) (x : Fin i.2.1.length → Fin i.1) :
    let xs := List.ofFn fun k : Fin i.2.1.length => (x k : ℕ)
    let ab := jointProd xs i.2.1 xs (1, 1)
    0 < ab.2 ∧ (ab.1 : ℝ) / ab.2 = b.joint x := by
  intro xs ab
  have hxlen : i.2.1.length = xs.length := by simp [xs]
  obtain ⟨hA, hB⟩ := jointProd_step xs i.2.1 xs 1 1 hxlen
  simp only [Nat.one_mul] at hA hB
  have hfactor : ∀ k : Fin i.2.1.length,
      let row := findRow xs (i.2.1[k]).1 (i.2.1[k]).2
      let frac := row.2.getD (xs.getD k 0) (0, 0)
      0 < frac.2 ∧
        (frac.1 : ℝ) / frac.2 =
          (b.cpt k fun j => x (Fin.castLE k.2.le j)).weights (x k) := by
    intro k
    have hk := hw.2.1 k k.2
    let u := (i.2.1[k]).1.map fun j => xs.getD j 0
    have hu_len : u.length = (i.2.1[k]).1.length := by simp [u]
    have hu_bound : ∀ a ∈ u, a < i.1 := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      have hjk : j < i.2.1.length := (hk.2.1 j hj).trans k.2
      have hjs : j < xs.length := by rw [← hxlen]; exact hjk
      rw [List.getD_eq_getElem _ _ hjs]
      simp [xs]
    obtain ⟨r₀, hr₀, hr₀u⟩ := exists_row_of_isNode hk hu_len hu_bound
    have hex : ∃ r ∈ (i.2.1[k]).2, rowMatches xs (i.2.1[k]).1 r = true :=
      ⟨r₀, hr₀, (rowMatches_eq_true_iff xs (i.2.1[k]).1 r₀).mpr hr₀u⟩
    obtain ⟨hmem, hmatch⟩ := findRow_spec_aux xs (i.2.1[k]).1 (i.2.1[k]).2 hex
    have hrow1 : (findRow xs (i.2.1[k]).1 (i.2.1[k]).2).1 = u :=
      (rowMatches_eq_true_iff xs (i.2.1[k]).1 _).mp hmatch
    have hdist := (hk.2.2.2.2 _ hmem).2.2
    have hxk : xs.getD k 0 = (x k : ℕ) := by
      rw [List.getD_eq_getElem _ _ (by rw [← hxlen]; exact k.2)]
      simp [xs]
    have hxklt : (x k : ℕ) < (findRow xs (i.2.1[k]).1 (i.2.1[k]).2).2.length := by
      rw [hdist.1]; exact (x k).2
    refine ⟨?_, ?_⟩
    · rw [hxk, List.getD_eq_getElem _ _ hxklt]
      exact (hdist.2.1 _ (List.getElem_mem hxklt)).1
    · have hy : ∀ j : b.pa k, ∃ m : ℕ, (i.2.1[k]).1[m]? = some (j.1 : ℕ) ∧
          (findRow xs (i.2.1[k]).1 (i.2.1[k]).2).1[m]? =
            some ((x (Fin.castLE k.2.le j.1) : Fin i.1) : ℕ) := by
        intro j
        have hjmem : (j.1 : ℕ) ∈ (i.2.1[k]).1 := (hb k).1 j.1 |>.mp j.2
        obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp hjmem
        refine ⟨m, by rw [List.getElem?_eq_getElem hm, hget], ?_⟩
        have hmu : m < u.length := by simp only [u, List.length_map]; exact hm
        rw [hrow1, List.getElem?_eq_getElem hmu]
        simp only [u, List.getElem_map, hget]
        have hjl : (j.1 : ℕ) < xs.length := by rw [← hxlen]; exact j.1.2.trans k.2
        rw [List.getD_eq_getElem _ _ hjl]
        simp only [xs, List.getElem_ofFn, Option.some.injEq]
        rfl
      have heq := (hb k).2 _ hmem (fun j => x (Fin.castLE k.2.le j)) hy (x k)
      rw [heq, hxk, List.getD_eq_getElem _ _ hxklt, List.getD_eq_getElem _ _ hxklt]
  refine ⟨?_, ?_⟩
  · rw [hB, List.prod_ofFn]
    exact Finset.prod_pos fun k _ => (hfactor k).1
  · rw [BayesNet.joint_eq_prod]
    rw [hA, hB, List.prod_ofFn, List.prod_ofFn, Nat.cast_prod, Nat.cast_prod,
      ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun k _ => (hfactor k).2

private theorem threshold_lt_iff {pPlus pMinus q A B : ℕ} (hq : 0 < q) (hB : 0 < B) :
    ((pPlus : ℝ) - pMinus) / q < (A : ℝ) / B ↔ pPlus * B < A * q + pMinus * B := by
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hBr : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  rw [div_lt_div_iff₀ hqr hBr, sub_mul, sub_lt_iff_lt_add]
  exact_mod_cast Iff.rfl

/-- **Soundness.** A passing certificate witnesses well-formedness and feasibility. -/
private theorem check_sound {i : MostProbableExplanationInstance} {xs : Certificate}
    (h : check i xs = true) : WellFormed i ∧ MostProbableExplanationFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hd, hnodes⟩, hevNodup⟩, hevB⟩, hq⟩, hxlen⟩, hxB⟩, hevAgree⟩, hthr⟩ := h
  have hw : WellFormed i := by
    refine ⟨hd, ?_, ?_, hevB, hq⟩
    · have := (nodesOkBool_eq_true i.1 hd 0 i.2.1).mp hnodes
      simpa using this
    · exact (nodupBool_eq_true Prod.fst _ (fun _ _ => rfl) i.2.2.1).mp hevNodup
  obtain ⟨b, hb⟩ := exists_bayesNet_encodes hw
  let x : Fin i.2.1.length → Fin i.1 := fun k =>
    ⟨xs[k.1]'(by rw [hxlen]; exact k.2), hxB _ (List.getElem_mem _)⟩
  have hxs : List.ofFn (fun k : Fin i.2.1.length => (x k : ℕ)) = xs :=
    List.ext_getElem (by simp [hxlen]) (by intro m hm1 hm2; simp [x])
  have hne : Nonempty (Fin i.1) := ⟨⟨0, hd⟩⟩
  obtain ⟨hBpos, hjoint⟩ := @jointProd_eq_joint i hw hne b hb x
  rw [hxs] at hBpos hjoint
  refine ⟨hw, hne, b, hb, x, ?_⟩
  have hag : ∀ e ∈ i.2.2.1, ∃ h : e.1 < i.2.1.length, (x ⟨e.1, h⟩ : ℕ) = e.2 := by
    intro e he
    have he1 := (hevB e he).1
    refine ⟨he1, ?_⟩
    have := hevAgree e he
    rw [List.getD_eq_getElem _ _ (by rw [hxlen]; exact he1)] at this
    exact this
  rw [ite_eq_left hag, ← hjoint, threshold]
  exact (threshold_lt_iff hq hBpos).mpr hthr

/-- **Completeness.** A feasible well-formed instance has a passing certificate of length
`nodes.length` with entries below `d`. -/
private theorem check_complete {i : MostProbableExplanationInstance}
    (hw : WellFormed i) (hf : MostProbableExplanationFeasible i) :
    ∃ xs : Certificate, xs.length = i.2.1.length ∧ (∀ a ∈ xs, a < i.1) ∧ check i xs = true := by
  classical
  obtain ⟨hne, b, hb, x, hlt⟩ := hf
  -- If `x` disagrees with the evidence, then `threshold i < 0`, and any assignment agreeing with
  -- the evidence has nonnegative joint probability `≥ 0 > threshold i`.
  have hex : ∃ x' : Fin i.2.1.length → Fin i.1,
      (∀ e ∈ i.2.2.1, ∃ h : e.1 < i.2.1.length, (x' ⟨e.1, h⟩ : ℕ) = e.2) ∧
        threshold i < b.joint x' := by
    by_cases hag : ∀ e ∈ i.2.2.1, ∃ h : e.1 < i.2.1.length, (x ⟨e.1, h⟩ : ℕ) = e.2
    · rw [ite_eq_left hag] at hlt
      exact ⟨x, hag, hlt⟩
    · rw [ite_eq_right hag] at hlt
      let x' : Fin i.2.1.length → Fin i.1 := fun k =>
        if h : ∃ e ∈ i.2.2.1, e.1 = k.1 then
          ⟨(Classical.choose h).2, (hw.2.2.2.1 _ (Classical.choose_spec h).1).2⟩
        else ⟨0, hw.1⟩
      refine ⟨x', ?_, hlt.trans_le (Chain.joint_nonneg _ _ _)⟩
      intro e he
      have he1 := (hw.2.2.2.1 e he).1
      refine ⟨he1, ?_⟩
      have h : ∃ e' ∈ i.2.2.1, e'.1 = e.1 := ⟨e, he, rfl⟩
      simp only [x', dite_eq_left h]
      obtain ⟨hc1, hc2⟩ := Classical.choose_spec h
      have hnodup := hw.2.2.1
      obtain ⟨m1, hm1, h1⟩ := List.mem_iff_getElem.mp hc1
      obtain ⟨m2, hm2, h2⟩ := List.mem_iff_getElem.mp he
      have hfst : (i.2.2.1.map Prod.fst)[m1]'(by simpa using hm1) =
          (i.2.2.1.map Prod.fst)[m2]'(by simpa using hm2) := by
        simp only [List.getElem_map, h1, h2, hc2]
      have hm : m1 = m2 := (List.Nodup.getElem_inj_iff hnodup).mp hfst
      subst hm
      rw [← h1, ← h2]
  obtain ⟨x', hag, hlt'⟩ := hex
  let xs : Certificate := List.ofFn fun k : Fin i.2.1.length => (x' k : ℕ)
  have hxlen : xs.length = i.2.1.length := by simp [xs]
  have hxB : ∀ a ∈ xs, a < i.1 := by
    intro a ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    exact (x' k).2
  obtain ⟨hBpos, hjoint⟩ := @jointProd_eq_joint i hw hne b hb x'
  refine ⟨xs, hxlen, hxB, ?_⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hw.1, ?_⟩, ?_⟩, hw.2.2.2.1⟩, hw.2.2.2.2⟩, hxlen⟩, hxB⟩, ?_⟩, ?_⟩
  · exact (nodesOkBool_eq_true i.1 hw.1 0 i.2.1).mpr (by simpa using hw.2.1)
  · exact (nodupBool_eq_true Prod.fst _ (fun _ _ => rfl) i.2.2.1).mpr hw.2.2.1
  · intro e he
    obtain ⟨h1, h2⟩ := hag e he
    rw [List.getD_eq_getElem _ _ (by rw [hxlen]; exact h1)]
    simpa [xs] using h2
  · rw [← hjoint, threshold] at hlt'
    exact (threshold_lt_iff hw.2.2.2.2 hBpos).mp hlt'

/-! ### Polynomial-time primitives on raw bit strings -/

private theorem polyId : IsPolyTime (fun x : List Bool => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyOfEq {β : Type} [BitstringEncoding β] {f g : List Bool → β}
    (hf : IsPolyTime f) (h : ∀ s, f s = g s) : IsPolyTime g :=
  (funext h) ▸ hf

@[simp] private theorem firstFrame_delimit_self (p : List Bool) :
    firstFrame (delimit p) = p := by
  simpa using firstFrame_delimit p []

@[simp] private theorem afterFrame_delimit_self (p : List Bool) :
    afterFrame (delimit p) = [] := by
  simpa using afterFrame_delimit p []

private theorem not_isEmpty_eq_decide_pos {p : List Bool} {n : ℕ} (h : decodeNat p = n) :
    (!p.isEmpty) = decide (0 < n) := by
  cases p with
  | nil =>
    have hn : n = 0 := h.symm
    subst hn
    rfl
  | cons b p =>
    have hne : decodeNat (b :: p) ≠ 0 := by
      intro h0
      exact List.cons_ne_nil b p ((decodeNat_eq_zero_iff _).mp h0)
    have hpos : 0 < n := by omega
    simp [hpos]

/-- Apply `f` when it lengthens its input by at most `k` bits; otherwise keep the input. -/
private def guard (k : ℕ) (f : List Bool → List Bool) (s : List Bool) : List Bool :=
  if decide ((f s).length ≤ (s ++ List.replicate k false).length) then f s else s

private theorem polyGuard (k : ℕ) {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (guard k f) :=
  polyIte ((polyPair (polyAppend polyId (polyConst (List.replicate k false))) hf).comp polyLengthLe)
    hf polyId

private theorem length_guard (k : ℕ) (f : List Bool → List Bool) (s : List Bool) :
    (guard k f s).length ≤ s.length + k := by
  unfold guard
  split
  · rename_i h
    simp only [decide_eq_true_eq, List.length_append, List.length_replicate] at h
    exact h
  · omega

private theorem guard_of {k : ℕ} {f : List Bool → List Bool} {s : List Bool}
    (hf : (f s).length ≤ s.length + k) : guard k f s = f s := by
  simp [guard, hf]

private theorem polyIterGuard (k : ℕ) {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => (guard k f)^[(bitEncode s).length + 1] s :=
  IsPolyTime.iterate (polyGuard k hf) (3 * k) fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_guard k f s
    omega

/-- A string of `false` bits of the same length as `s`. -/
private def zerosOf : List Bool → List Bool :=
  scan (fun (_ : Unit) (_ : Bool) => ((), [false])) (fun _ => []) ()

private theorem zerosOf_eq (s : List Bool) : zerosOf s = List.replicate s.length false := by
  induction s with
  | nil => rfl
  | cons _ s ih => simpa [zerosOf, scan, List.replicate_succ] using ih

private theorem polyZerosOf : IsPolyTime zerosOf := polyScan _ _ _

private def stepDrop (s : List Bool) : List Bool :=
  delimit (firstFrame s).tail ++
    if (firstFrame s).isEmpty then afterFrame s else (afterFrame s).tail

private theorem stepDrop_iterate : ∀ (k : ℕ) (a u : List Bool), a.length ≤ k →
    (guard 0 stepDrop)^[k] (delimit a ++ u) = delimit [] ++ u.drop a.length
  | 0, a, u, h => by
    rw [List.eq_nil_of_length_eq_zero (by omega : a.length = 0)]
    simp
  | k + 1, a, u, h => by
    rw [Function.iterate_succ_apply]
    cases a with
    | nil =>
      have h1 : stepDrop (delimit [] ++ u) = delimit [] ++ u := by simp [stepDrop]
      rw [guard_of (by rw [h1]; omega), h1]
      exact stepDrop_iterate k [] u (by simp)
    | cons b a =>
      have h1 : stepDrop (delimit (b :: a) ++ u) = delimit a ++ u.tail := by
        simp [stepDrop]
      have hlen : (stepDrop (delimit (b :: a) ++ u)).length ≤
          (delimit (b :: a) ++ u).length + 0 := by
        rw [h1]
        simp only [List.length_append, length_delimit, List.length_cons, List.length_tail]
        omega
      rw [guard_of hlen, h1, stepDrop_iterate k a u.tail (by simp at h; omega)]
      simp [List.drop_tail]

/-- Drop `a.length` bits from `u`. -/
private def dropLen (a u : List Bool) : List Bool :=
  afterFrame ((guard 0 stepDrop)^[(bitEncode (delimit a ++ u)).length + 1] (delimit a ++ u))

private theorem dropLen_eq (a u : List Bool) : dropLen a u = u.drop a.length := by
  unfold dropLen
  rw [stepDrop_iterate]
  · simp
  · rw [length_bitEncode_bits]; simp only [List.length_append, length_delimit]; omega

private theorem polyDropLen {a u : List Bool → List Bool} (ha : IsPolyTime a) (hu : IsPolyTime u) :
    IsPolyTime fun s => dropLen (a s) (u s) := by
  have hstep : IsPolyTime stepDrop :=
    polyPack (polyFirstFrame.comp polyTail)
      (polyIte (polyFirstFrame.comp polyIsEmpty) polyAfterFrame (polyAfterFrame.comp polyTail))
  exact ((polyPack ha hu).comp (polyIterGuard 0 hstep)).comp polyAfterFrame

/-- Frame `x` alongside padding before `rest`, with combined prefix length `2 * target.length + 2`
whenever `x.length ≤ target.length`. -/
private def padBox (target x rest : List Bool) : List Bool :=
  delimit x ++ (delimit (dropLen x (zerosOf target)) ++ rest)

@[simp] private theorem firstFrame_padBox (target x rest : List Bool) :
    firstFrame (padBox target x rest) = x := by
  simp [padBox]

@[simp] private theorem afterFrame_afterFrame_padBox (target x rest : List Bool) :
    afterFrame (afterFrame (padBox target x rest)) = rest := by
  simp [padBox]

private theorem length_padBox {target x : List Bool} (rest : List Bool)
    (h : x.length ≤ target.length) :
    (padBox target x rest).length = 2 * target.length + 2 + rest.length := by
  simp only [padBox, List.length_append, length_delimit, dropLen_eq, zerosOf_eq,
    List.length_drop, List.length_replicate]
  omega

private theorem polyPadBox {target x rest : List Bool → List Bool}
    (ht : IsPolyTime target) (hx : IsPolyTime x) (hr : IsPolyTime rest) :
    IsPolyTime fun s => padBox (target s) (x s) (rest s) :=
  polyPack hx (polyPack (polyDropLen hx (ht.comp polyZerosOf)) hr)

/-! ### Reversal, canonical trimming, binary addition, and binary multiplication -/

private def stepRev (s : List Bool) : List Bool :=
  delimit (firstFrame s).tail ++
    if (firstFrame s).isEmpty then afterFrame s
    else (firstFrame s).headD false :: afterFrame s

private theorem stepRev_iterate : ∀ (k : ℕ) (a b : List Bool), a.length ≤ k →
    (guard 0 stepRev)^[k] (delimit a ++ b) = delimit [] ++ (a.reverse ++ b)
  | 0, a, b, h => by
    rw [List.eq_nil_of_length_eq_zero (by omega : a.length = 0)]
    simp
  | k + 1, a, b, h => by
    rw [Function.iterate_succ_apply]
    cases a with
    | nil =>
      have h1 : stepRev (delimit [] ++ b) = delimit [] ++ b := by simp [stepRev]
      rw [guard_of (by rw [h1]; omega), h1]
      exact stepRev_iterate k [] b (by simp)
    | cons c a =>
      have h1 : stepRev (delimit (c :: a) ++ b) = delimit a ++ (c :: b) := by simp [stepRev]
      have hlen : (stepRev (delimit (c :: a) ++ b)).length ≤
          (delimit (c :: a) ++ b).length + 0 := by
        rw [h1]
        simp only [List.length_append, length_delimit, List.length_cons]
        omega
      rw [guard_of hlen, h1, stepRev_iterate k a (c :: b) (by simp at h; omega)]
      simp

private theorem polyReverse : IsPolyTime (List.reverse : List Bool → List Bool) := by
  have hstep : IsPolyTime stepRev :=
    polyPack (polyFirstFrame.comp polyTail)
      (polyIte (polyFirstFrame.comp polyIsEmpty) polyAfterFrame
        (polyAppend ((polyHead polyFirstFrame).comp isPolyTime_singleton) polyAfterFrame))
  have h := ((polyPack polyId (polyConst [])).comp (polyIterGuard 0 hstep)).comp polyAfterFrame
  refine polyOfEq h fun s => ?_
  simp only [Function.comp_apply]
  rw [stepRev_iterate _ s [] (by
    rw [length_bitEncode_bits]; simp only [List.length_append, length_delimit]; omega)]
  simp only [afterFrame_delimit, List.append_nil]

private def dropFalseStep (q b : Bool) : Bool × List Bool :=
  if q || b then (true, [b]) else (false, [])

/-- Drop leading `false` bits. -/
private def dropFalse : List Bool → List Bool :=
  scan dropFalseStep (fun _ => []) false

private theorem polyDropFalse : IsPolyTime dropFalse := polyScan _ _ _

private theorem scan_dropFalse_true (l : List Bool) :
    scan dropFalseStep (fun _ => []) true l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [scan, dropFalseStep, ih]

private theorem dropFalse_cons_true (l : List Bool) : dropFalse (true :: l) = true :: l := by
  simp [dropFalse, scan, dropFalseStep, scan_dropFalse_true]

private theorem dropFalse_cons_false (l : List Bool) : dropFalse (false :: l) = dropFalse l := by
  simp [dropFalse, scan, dropFalseStep]

private theorem bitsVal_append_singleton (l : List Bool) (b : Bool) :
    bitsVal (l ++ [b]) = bitsVal l + 2 ^ l.length * b.toNat := by
  induction l with
  | nil => cases b <;> rfl
  | cons c l ih =>
    simp only [List.cons_append, bitsVal, List.foldr_cons, List.length_cons, pow_succ'] at ih ⊢
    cases c <;> cases b <;> simp at ih ⊢ <;> omega

private theorem bitsVal_dropFalse_reverse (l : List Bool) :
    bitsVal (dropFalse l).reverse = bitsVal l.reverse := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b with
    | true => rw [dropFalse_cons_true]
    | false =>
      rw [dropFalse_cons_false, ih, List.reverse_cons, bitsVal_append_singleton]
      simp

private theorem getLast?_dropFalse_reverse (l : List Bool) :
    (dropFalse l).reverse.getLast? ≠ some false := by
  induction l with
  | nil => simp [dropFalse, scan]
  | cons b l ih =>
    cases b with
    | true => rw [dropFalse_cons_true, List.reverse_cons, List.getLast?_concat]; simp
    | false => rw [dropFalse_cons_false]; exact ih

private theorem encodeNat_bitsVal_of_no_trailing_false : ∀ l : List Bool,
    l.getLast? ≠ some false → encodeNat (bitsVal l) = l
  | [], _ => rfl
  | [false], h => absurd rfl h
  | [true], _ => rfl
  | b :: c :: r, h => by
    have h' : (c :: r).getLast? ≠ some false := by simpa [List.getLast?_cons_cons] using h
    have ih := encodeNat_bitsVal_of_no_trailing_false (c :: r) h'
    have hne : bitsVal (c :: r) ≠ 0 := by
      intro h0
      rw [h0] at ih
      exact List.cons_ne_nil c r ih.symm
    have hval : bitsVal (b :: c :: r) = 2 * bitsVal (c :: r) + b.toNat := by
      cases b <;> rfl
    have hne' : bitsVal (b :: c :: r) ≠ 0 := by omega
    rw [encodeNat_eq_cons hne', hval]
    cases b with
    | false =>
      simp [Bool.toNat_false, ih]
    | true =>
      have h1 : (2 * bitsVal (c :: r) + 1) % 2 = 1 := by omega
      have h2 : (2 * bitsVal (c :: r) + 1) / 2 = bitsVal (c :: r) := by omega
      simp only [Bool.toNat_true, h1, decide_true, h2, ih]

private theorem trim_reverse_eq_encodeNat (l : List Bool) :
    (dropFalse l).reverse = encodeNat (bitsVal l.reverse) := by
  rw [← bitsVal_dropFalse_reverse l]
  exact (encodeNat_bitsVal_of_no_trailing_false _ (getLast?_dropFalse_reverse l)).symm

/-! #### Binary addition -/

private def stAdd (a b : List Bool) (c : Bool) (r : List Bool) : List Bool :=
  delimit a ++ (delimit b ++ (delimit [c] ++ r))

private def stepAdd (s : List Bool) : List Bool :=
  let a := firstFrame s
  let b := firstFrame (afterFrame s)
  let c := (firstFrame (afterFrame (afterFrame s))).headD false
  let r := afterFrame (afterFrame (afterFrame s))
  if a.isEmpty && b.isEmpty && !c then s
  else
    let x := a.headD false
    let y := b.headD false
    let sumBit := xor x (xor y c)
    let carry' := (x && y) || (c && (x || y))
    stAdd a.tail b.tail carry' (sumBit :: r)

private theorem bitsVal_cons_headD (l : List Bool) :
    bitsVal l = (l.headD false).toNat + 2 * bitsVal l.tail := by
  cases l with
  | nil => rfl
  | cons b l =>
    cases b with
    | false => simp [bitsVal]
    | true => simp [bitsVal]; omega

private theorem stepAdd_iterate : ∀ (k : ℕ) (a b : List Bool) (c : Bool) (r : List Bool),
    ((a = [] ∧ b = [] ∧ c = false) ∨ max a.length b.length + 1 ≤ k) →
      ∃ r', (guard 1 stepAdd)^[k] (stAdd a b c r) = stAdd [] [] false r' ∧
        bitsVal r'.reverse =
          bitsVal r.reverse + 2 ^ r.length * (bitsVal a + bitsVal b + c.toNat)
  | 0, a, b, c, r, h => by
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · exact ⟨r, rfl, by simp [bitsVal]⟩
    · omega
  | k + 1, a, b, c, r, h => by
    rw [Function.iterate_succ_apply]
    by_cases hdone : (a.isEmpty && b.isEmpty && !c) = true
    · simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hdone
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hdone
      have hs : stepAdd (stAdd [] [] false r) = stAdd [] [] false r := by simp [stepAdd, stAdd]
      rw [guard_of (by rw [hs]; omega), hs]
      have hfix : ∀ t, (guard 1 stepAdd)^[t] (stAdd [] [] false r) = stAdd [] [] false r := fun t =>
        Function.iterate_fixed (by rw [guard_of (by rw [hs]; omega), hs]) t
      exact ⟨r, hfix k, by simp [bitsVal]⟩
    · have hdonef : (a.isEmpty && b.isEmpty && !c) = false := Bool.eq_false_iff.mpr hdone
      have hs : stepAdd (stAdd a b c r) =
          stAdd a.tail b.tail
            ((a.headD false && b.headD false) || (c && (a.headD false || b.headD false)))
            ((xor (a.headD false) (xor (b.headD false) c)) :: r) := by
        simp only [stepAdd, stAdd, firstFrame_delimit, afterFrame_delimit, List.headD_cons,
          hdonef, Bool.false_eq_true, ↓reduceIte]
      have hlen : (stepAdd (stAdd a b c r)).length ≤ (stAdd a b c r).length + 1 := by
        rw [hs]
        simp only [stAdd, List.length_append, length_delimit, List.length_cons, List.length_tail]
        cases a <;> cases b <;> simp <;> omega
      rw [guard_of hlen, hs]
      have hk : (a.tail = [] ∧ b.tail = [] ∧
          ((a.headD false && b.headD false) || (c && (a.headD false || b.headD false))) = false) ∨
          max a.tail.length b.tail.length + 1 ≤ k := by
        cases a <;> cases b
        · cases c
          · simp at hdone
          · exact Or.inl ⟨rfl, rfl, rfl⟩
        · rcases h with ⟨_, hb, _⟩ | h
          · simp at hb
          · right; simp at h ⊢; omega
        · rcases h with ⟨ha, _, _⟩ | h
          · simp at ha
          · right; simp at h ⊢; omega
        · rcases h with ⟨ha, _, _⟩ | h
          · simp at ha
          · right; simp at h ⊢; omega
      obtain ⟨r', hrun, hval⟩ := stepAdd_iterate k a.tail b.tail _ _ hk
      refine ⟨r', hrun, ?_⟩
      rw [hval, List.reverse_cons, bitsVal_append_singleton, List.length_reverse,
        List.length_cons, pow_succ']
      have hbit : (xor (a.headD false) (xor (b.headD false) c)).toNat +
          2 * ((a.headD false && b.headD false) || (c && (a.headD false || b.headD false))).toNat =
          (a.headD false).toNat + (b.headD false).toNat + c.toNat := by
        cases a.headD false <;> cases b.headD false <;> cases c <;> decide
      have ha := bitsVal_cons_headD a
      have hb := bitsVal_cons_headD b
      calc bitsVal r.reverse + 2 ^ r.length * (xor (a.headD false) (xor (b.headD false) c)).toNat +
            2 * 2 ^ r.length * (bitsVal a.tail + bitsVal b.tail +
              ((a.headD false && b.headD false) ||
                (c && (a.headD false || b.headD false))).toNat)
          = bitsVal r.reverse + 2 ^ r.length *
              (((xor (a.headD false) (xor (b.headD false) c)).toNat +
                2 * ((a.headD false && b.headD false) ||
                  (c && (a.headD false || b.headD false))).toNat) +
                2 * bitsVal a.tail + 2 * bitsVal b.tail) := by ring
        _ = bitsVal r.reverse + 2 ^ r.length * (bitsVal a + bitsVal b + c.toNat) := by
            rw [hbit, ha, hb]; ring

/-- Canonical binary sum of two raw natural-number payloads:
`natAdd a b = encodeNat (decodeNat a + decodeNat b)`. -/
private def natAdd (a b : List Bool) : List Bool :=
  let init := stAdd (Cslib.Complexity.FramedCNF.normalizeNat a)
    (Cslib.Complexity.FramedCNF.normalizeNat b) false []
  let fin := (guard 1 stepAdd)^[(bitEncode init).length + 1] init
  let res := afterFrame (afterFrame (afterFrame fin))
  (dropFalse res).reverse

private theorem natAdd_eq (a b : List Bool) :
    natAdd a b = encodeNat (decodeNat a + decodeNat b) := by
  unfold natAdd
  dsimp only
  set na := Cslib.Complexity.FramedCNF.normalizeNat a
  set nb := Cslib.Complexity.FramedCNF.normalizeNat b
  have hk : max na.length nb.length + 1 ≤ (bitEncode (stAdd na nb false [])).length + 1 := by
    rw [length_bitEncode_bits]
    simp only [stAdd, List.length_append, length_delimit]
    omega
  obtain ⟨r', hrun, hval⟩ := stepAdd_iterate _ na nb false [] (Or.inr hk)
  rw [hrun]
  simp only [stAdd, afterFrame_delimit]
  rw [trim_reverse_eq_encodeNat, hval]
  have hna : bitsVal na = decodeNat a := by
    rw [show na = encodeNat (decodeNat a) from
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode a, bitsVal_encodeNat]
  have hnb : bitsVal nb = decodeNat b := by
    rw [show nb = encodeNat (decodeNat b) from
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode b, bitsVal_encodeNat]
  rw [hna, hnb]
  simp [bitsVal]

private theorem polyStepAdd : IsPolyTime stepAdd := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := hF
  have hb := hA.comp hF
  have hc := polyHead ((hA.comp hA).comp hF)
  have hr := (hA.comp hA).comp hA
  have hdone := combine Bool.and (combine Bool.and (ha.comp polyIsEmpty) (hb.comp polyIsEmpty))
    (polyNotB hc)
  have hx := polyHead ha
  have hy := polyHead hb
  have hsum := combine xor hx (combine xor hy hc)
  have hcar :=
    combine Bool.or (combine Bool.and hx hy) (combine Bool.and hc (combine Bool.or hx hy))
  exact polyIte hdone polyId
    (polyPack (ha.comp polyTail) (polyPack (hb.comp polyTail)
      (polyPack (hcar.comp isPolyTime_singleton)
        (polyAppend (hsum.comp isPolyTime_singleton) hr))))

private theorem polyNatAdd {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => natAdd (a s) (b s) := by
  have hN := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hinit : IsPolyTime fun s => stAdd (Cslib.Complexity.FramedCNF.normalizeNat (a s))
      (Cslib.Complexity.FramedCNF.normalizeNat (b s)) false [] :=
    polyPack (ha.comp hN) (polyPack (hb.comp hN) (polyPack (polyConst [false]) (polyConst [])))
  exact (((hinit.comp (polyIterGuard 1 polyStepAdd)).comp
    (polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame))).comp polyDropFalse).comp polyReverse

/-! #### Binary multiplication -/

private def stMul (aRev b target acc : List Bool) : List Bool :=
  delimit aRev ++ (delimit b ++ (delimit target ++ padBox target acc []))

private def stepMul (s : List Bool) : List Bool :=
  let aRev := firstFrame s
  let b := firstFrame (afterFrame s)
  let target := firstFrame (afterFrame (afterFrame s))
  let acc := firstFrame (afterFrame (afterFrame (afterFrame s)))
  if aRev.isEmpty then s
  else
    let acc2 := natAdd acc acc
    let acc' := if aRev.headD false then natAdd acc2 b else acc2
    stMul aRev.tail b target acc'

private theorem stepMul_iterate (bVal : ℕ) (target : List Bool) :
    ∀ (k : ℕ) (aRev : List Bool) (accVal : ℕ),
      aRev.length ≤ k →
      (accVal * 2 ^ aRev.length + bitsVal aRev.reverse * bVal).size ≤ target.length →
      (guard 0 stepMul)^[k] (stMul aRev (encodeNat bVal) target (encodeNat accVal)) =
        stMul [] (encodeNat bVal) target
          (encodeNat (accVal * 2 ^ aRev.length + bitsVal aRev.reverse * bVal))
  | 0, aRev, accVal, hk, _ => by
    rw [List.eq_nil_of_length_eq_zero (by omega : aRev.length = 0)]
    simp [bitsVal]
  | k + 1, aRev, accVal, hk, hsz => by
    rw [Function.iterate_succ_apply]
    cases aRev with
    | nil =>
      have hs : stepMul (stMul [] (encodeNat bVal) target (encodeNat accVal)) =
          stMul [] (encodeNat bVal) target (encodeNat accVal) := by
        simp [stepMul, stMul]
      rw [guard_of (by rw [hs]; omega), hs]
      exact stepMul_iterate bVal target k [] accVal (by simp) hsz
    | cons bit aRev =>
      let acc' := accVal + accVal + if bit then bVal else 0
      have hinv : acc' * 2 ^ aRev.length + bitsVal aRev.reverse * bVal =
          accVal * 2 ^ (bit :: aRev).length + bitsVal (bit :: aRev).reverse * bVal := by
        rw [List.reverse_cons, bitsVal_append_singleton, List.length_reverse, List.length_cons,
          pow_succ']
        cases bit <;> simp only [acc', Bool.toNat_true, Bool.toNat_false, ↓reduceIte,
          Bool.false_eq_true] <;> ring
      have hacc_le : accVal ≤ accVal * 2 ^ (bit :: aRev).length +
          bitsVal (bit :: aRev).reverse * bVal := by
        have h1 : 1 ≤ 2 ^ (bit :: aRev).length := Nat.one_le_pow _ _ (by decide)
        nlinarith
      have hacc'_le : acc' ≤ accVal * 2 ^ (bit :: aRev).length +
          bitsVal (bit :: aRev).reverse * bVal := by
        rw [← hinv]
        have h1 : 1 ≤ 2 ^ aRev.length := Nat.one_le_pow _ _ (by decide)
        nlinarith
      have hacc_sz : (encodeNat accVal).length ≤ target.length := by
        rw [BinaryNatEncoding.length_encodeNat]
        exact (Nat.size_le_size hacc_le).trans hsz
      have hacc'_sz : (encodeNat acc').length ≤ target.length := by
        rw [BinaryNatEncoding.length_encodeNat]
        exact (Nat.size_le_size hacc'_le).trans hsz
      have hs : stepMul (stMul (bit :: aRev) (encodeNat bVal) target (encodeNat accVal)) =
          stMul aRev (encodeNat bVal) target (encodeNat acc') := by
        simp only [stepMul, stMul, firstFrame_delimit, afterFrame_delimit, firstFrame_padBox,
          List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
          natAdd_eq, decode_encodeNat]
        cases bit <;> simp [acc']
      have hlen :
          (stepMul (stMul (bit :: aRev) (encodeNat bVal) target (encodeNat accVal))).length ≤
          (stMul (bit :: aRev) (encodeNat bVal) target (encodeNat accVal)).length + 0 := by
        rw [hs]
        simp only [stMul, List.length_append, length_delimit, List.length_cons,
          length_padBox [] hacc_sz, length_padBox [] hacc'_sz]
        omega
      rw [guard_of hlen, hs, ← hinv]
      exact stepMul_iterate bVal target k aRev acc' (by simp at hk; omega) (by rw [hinv]; exact hsz)

/-- Canonical binary product of two raw natural-number payloads:
`natMul a b = encodeNat (decodeNat a * decodeNat b)`. -/
private def natMul (a b : List Bool) : List Bool :=
  let na := Cslib.Complexity.FramedCNF.normalizeNat a
  let nb := Cslib.Complexity.FramedCNF.normalizeNat b
  let target := na ++ nb ++ [false]
  let init := stMul na.reverse nb target []
  let fin := (guard 0 stepMul)^[(bitEncode init).length + 1] init
  firstFrame (afterFrame (afterFrame (afterFrame fin)))

private theorem natMul_eq (a b : List Bool) :
    natMul a b = encodeNat (decodeNat a * decodeNat b) := by
  unfold natMul
  dsimp only
  set na := Cslib.Complexity.FramedCNF.normalizeNat a
  set nb := Cslib.Complexity.FramedCNF.normalizeNat b
  have hna : na = encodeNat (decodeNat a) :=
    Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode a
  have hnb : nb = encodeNat (decodeNat b) :=
    Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode b
  have hprod_sz : (0 * 2 ^ na.reverse.length + bitsVal na.reverse.reverse * decodeNat b).size ≤
      (na ++ nb ++ [false]).length := by
    rw [List.reverse_reverse, hna, bitsVal_encodeNat, Nat.zero_mul, Nat.zero_add]
    have h1 : decodeNat a < 2 ^ (decodeNat a).size := Nat.lt_size_self _
    have h2 : decodeNat b < 2 ^ (decodeNat b).size := Nat.lt_size_self _
    have hlt : decodeNat a * decodeNat b < 2 ^ ((decodeNat a).size + (decodeNat b).size + 1) := by
      rw [pow_succ, pow_add]
      nlinarith [Nat.one_le_pow (decodeNat a).size 2 (by decide),
        Nat.one_le_pow (decodeNat b).size 2 (by decide)]
    have := Nat.size_le.mpr hlt
    simp only [List.length_append, List.length_singleton, hnb,
      BinaryNatEncoding.length_encodeNat]
    exact this
  have hk : na.reverse.length ≤
      (bitEncode (stMul na.reverse nb (na ++ nb ++ [false]) [])).length + 1 := by
    rw [length_bitEncode_bits]
    simp only [stMul, List.length_append, length_delimit]
    omega
  have hrun := stepMul_iterate (decodeNat b) (na ++ nb ++ [false])
    ((bitEncode (stMul na.reverse nb (na ++ nb ++ [false]) [])).length + 1)
    na.reverse 0 hk hprod_sz
  rw [← hnb] at hrun
  change firstFrame (afterFrame (afterFrame (afterFrame
    ((guard 0 stepMul)^[(bitEncode (stMul na.reverse nb (na ++ nb ++ [false]) [])).length + 1]
      (stMul na.reverse nb (na ++ nb ++ [false]) (encodeNat 0)))))) = _
  rw [hrun]
  simp only [stMul, afterFrame_delimit, firstFrame_padBox,
    List.reverse_reverse, Nat.zero_mul, Nat.zero_add, hna, bitsVal_encodeNat]

private theorem polyStepMul : IsPolyTime stepMul := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := hF
  have hb := hA.comp hF
  have ht := (hA.comp hA).comp hF
  have hacc := ((hA.comp hA).comp hA).comp hF
  have hacc2 := polyNatAdd hacc hacc
  have hacc' := polyIte (polyHead ha) (polyNatAdd hacc2 hb) hacc2
  have hraw := polyIte (ha.comp polyIsEmpty) polyId
    (polyPack (ha.comp polyTail)
      (polyPack hb (polyPack ht (polyPadBox ht hacc' (polyConst [])))))
  exact polyOfEq hraw fun s => by simp only [Function.comp_apply, stepMul, stMul]

private theorem polyNatMul {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => natMul (a s) (b s) := by
  have hN := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hna := ha.comp hN
  have hnb := hb.comp hN
  have htarget := polyAppend (polyAppend hna hnb) (polyConst [false])
  have hinit := polyPack (hna.comp polyReverse)
    (polyPack hnb (polyPack htarget (polyPadBox htarget (polyConst []) (polyConst []))))
  have hraw := (hinit.comp (polyIterGuard 0 polyStepMul)).comp
    (polyAfterFrame.comp (polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame)))
  exact polyOfEq hraw fun s => by simp only [Function.comp_apply, natMul, stMul]

/-! ### Pairwise distinctness and linear search over framed lists -/

private def stepNodup (eq : List Bool → List Bool → Bool) (s : List Bool) : List Bool :=
  let v := (firstFrame s).headD false
  let xs := afterFrame s
  if xs.isEmpty then s
  else delimit [v && allF (fun a b => !eq a b) (firstFrame xs) (afterFrame xs)] ++ afterFrame xs

private theorem stepNodup_iterate (eq : List Bool → List Bool → Bool) :
    ∀ (k : ℕ) (bs : List (List Bool)) (v : Bool), bs.length ≤ k →
      (guard 0 (stepNodup eq))^[k] (delimit [v] ++ (bs.map delimit).flatten) =
        delimit [v && nodupBool eq bs] ++ []
  | 0, bs, v, hk => by
    rw [List.eq_nil_of_length_eq_zero (by omega : bs.length = 0)]
    simp [nodupBool]
  | k + 1, bs, v, hk => by
    rw [Function.iterate_succ_apply]
    cases bs with
    | nil =>
      simp only [List.map_nil, List.flatten_nil]
      have hs : stepNodup eq (delimit [v] ++ []) = delimit [v] ++ [] := by simp [stepNodup]
      rw [guard_of (by rw [hs]; omega), hs]
      exact stepNodup_iterate eq k [] v (by simp)
    | cons b bs =>
      have hne : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
        cases b <;> simp [delimit]
      have hs : stepNodup eq (delimit [v] ++ (delimit b ++ (bs.map delimit).flatten)) =
          delimit [v && bs.all (fun c => !eq b c)] ++ (bs.map delimit).flatten := by
        simp [stepNodup, hne, allF, undelimitBlocks_flatten_delimit]
      have hlen : (stepNodup eq (delimit [v] ++ (delimit b ++ (bs.map delimit).flatten))).length ≤
          (delimit [v] ++ (delimit b ++ (bs.map delimit).flatten)).length + 0 := by
        rw [hs]
        simp only [List.length_append, length_delimit, List.length_singleton]
        omega
      simp only [List.map_cons, List.flatten_cons]
      rw [guard_of hlen, hs, stepNodup_iterate eq k bs _ (by simp at hk; omega)]
      simp [nodupBool, Bool.and_assoc]

/-- Pairwise distinctness of the frames of `xs` with respect to `eq`. -/
private def nodupRaw (eq : List Bool → List Bool → Bool) (xs : List Bool) : Bool :=
  (firstFrame ((guard 0 (stepNodup eq))^[(bitEncode (delimit [true] ++ xs)).length + 1]
    (delimit [true] ++ xs))).headD false

private theorem nodupRaw_decode {α : Type} [BitstringEncoding α]
    {eq : List Bool → List Bool → Bool} {eq' : α → α → Bool} {x : List Bool} {as : List α}
    (hx : bitDecode (α := List α) x = some as)
    (heq : ∀ b₁ b₂ a₁ a₂, bitDecode b₁ = some a₁ → bitDecode b₂ = some a₂ → eq b₁ b₂ = eq' a₁ a₂) :
    nodupRaw eq x = nodupBool eq' as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  have ex := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have hk : bs.length ≤ (bitEncode (delimit [true] ++ x)).length + 1 := by
    have := Cslib.Complexity.PolynomialEncoding.blocks_length_le hb
    rw [length_bitEncode_bits]
    simp only [List.length_append, length_delimit]
    omega
  unfold nodupRaw
  rw [ex, stepNodup_iterate eq _ bs true (by rw [← ex]; exact hk)]
  simp only [firstFrame_delimit, List.headD_cons, Bool.true_and]
  clear hx hb hm ex hk
  induction hf with
  | nil => rfl
  | cons hba hrest ih =>
    simp only [nodupBool, ih]
    congr 1
    clear ih
    induction hrest with
    | nil => rfl
    | cons hba' _ ih' => simp [heq _ _ _ _ hba hba', ih']

private theorem polyNodupRaw {eq : List Bool → List Bool → Bool}
    (heq : IsPolyTime fun s => eq (firstFrame s) (afterFrame s))
    {xs : List Bool → List Bool} (hxs : IsPolyTime xs) :
    IsPolyTime fun s => nodupRaw eq (xs s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hstep : IsPolyTime (stepNodup eq) :=
    polyIte (hA.comp polyIsEmpty) polyId
      (polyPack ((combine Bool.and (polyHead hF)
        (polyAllF (polyNotB heq) (hA.comp hF) (hA.comp hA))).comp isPolyTime_singleton)
        (hA.comp hA))
  exact ((polyPack (polyConst [true]) hxs).comp (polyIterGuard 0 hstep)).comp (polyHead hF)

private def stFind (c : List Bool) (found : Bool) (res xs : List Bool) : List Bool :=
  delimit c ++ (delimit [found] ++ (delimit res ++ xs))

private def stepFind (P : List Bool → List Bool → Bool) (s : List Bool) : List Bool :=
  let c := firstFrame s
  let found := (firstFrame (afterFrame s)).headD false
  let res := firstFrame (afterFrame (afterFrame s))
  let xs := afterFrame (afterFrame (afterFrame s))
  if xs.isEmpty then s
  else
    let r := firstFrame xs
    let xs' := afterFrame xs
    if !found && P c r then stFind c true r xs' else stFind c found res xs'

private theorem stepFind_iterate (P : List Bool → List Bool → Bool) (c : List Bool) :
    ∀ (k : ℕ) (bs : List (List Bool)) (found : Bool) (res : List Bool),
      bs.length ≤ k → (found = false → res = []) →
      ∃ found', (guard 0 (stepFind P))^[k] (stFind c found res (bs.map delimit).flatten) =
        stFind c found' (if found then res else (bs.find? (P c)).getD []) []
  | 0, bs, found, res, hk, hres => by
    rw [List.eq_nil_of_length_eq_zero (by omega : bs.length = 0)]
    cases found <;> simp [hres]
  | k + 1, bs, found, res, hk, hres => by
    rw [Function.iterate_succ_apply]
    cases bs with
    | nil =>
      simp only [List.map_nil, List.flatten_nil]
      have hs : stepFind P (stFind c found res []) = stFind c found res [] := by
        simp [stepFind, stFind]
      rw [guard_of (by rw [hs]; omega), hs]
      exact stepFind_iterate P c k [] found res (by simp) hres
    | cons b bs =>
      have hne : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
        cases b <;> simp [delimit]
      simp only [List.map_cons, List.flatten_cons]
      by_cases hhit : (!found && P c b) = true
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hhit
        obtain ⟨rfl, hPb⟩ := hhit
        have hres0 : res = [] := hres rfl
        subst hres0
        have hs : stepFind P (stFind c false [] (delimit b ++ (bs.map delimit).flatten)) =
            stFind c true b (bs.map delimit).flatten := by
          simp [stepFind, stFind, hne, hPb]
        have hlen :
            (stepFind P (stFind c false [] (delimit b ++ (bs.map delimit).flatten))).length ≤
            (stFind c false [] (delimit b ++ (bs.map delimit).flatten)).length + 0 := by
          rw [hs]
          simp only [stFind, List.length_append, length_delimit, List.length_nil,
            List.length_singleton]
          omega
        rw [guard_of hlen, hs]
        obtain ⟨f', hf'⟩ := stepFind_iterate P c k bs true b (by simp at hk; omega) (by simp)
        refine ⟨f', ?_⟩
        simpa [hPb] using hf'
      · have hs : stepFind P (stFind c found res (delimit b ++ (bs.map delimit).flatten)) =
            stFind c found res (bs.map delimit).flatten := by
          simp [stepFind, stFind, hne, hhit]
        have hlen :
            (stepFind P (stFind c found res (delimit b ++ (bs.map delimit).flatten))).length ≤
            (stFind c found res (delimit b ++ (bs.map delimit).flatten)).length + 0 := by
          rw [hs]
          simp only [stFind, List.length_append, length_delimit, List.length_singleton]
          omega
        rw [guard_of hlen, hs]
        obtain ⟨f', hf'⟩ := stepFind_iterate P c k bs found res (by simp at hk; omega) hres
        refine ⟨f', ?_⟩
        cases found with
        | true => simpa using hf'
        | false =>
          have hPb : P c b = false := by simpa using hhit
          simpa [hPb] using hf'

/-- The payload of the first frame `r` of `xs` satisfying `P c r`, or `[]` if none. -/
private def findRaw (P : List Bool → List Bool → Bool) (c xs : List Bool) : List Bool :=
  let init := stFind c false [] xs
  firstFrame (afterFrame (afterFrame ((guard 0 (stepFind P))^[(bitEncode init).length + 1] init)))

private theorem decodeNat_frameAt_eq_getD {W : List Bool} {xs : List ℕ}
    (hW : bitDecode (α := List ℕ) W = some xs) (j : List Bool) :
    decodeNat (frameAt j W) = xs.getD (decodeNat j) 0 := by
  by_cases hlt : decodeNat j < xs.length
  · rw [List.getD_eq_getElem _ _ hlt]
    exact Option.some.inj (frameAt_decode hW hlt)
  · have hW' := hW
    change (undelimitBlocks W).bind (List.mapM bitDecode) = some xs at hW'
    obtain ⟨bs, hbw, hmw⟩ := Option.bind_eq_some_iff.mp hW'
    have hl := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some bitDecode hmw
    simp only [frameAt, hbw]
    rw [List.getD_eq_default bs [] (by omega), List.getD_eq_default xs 0 (by omega)]
    rfl

private theorem findRaw_decode {α : Type} [BitstringEncoding α]
    {P : List Bool → List Bool → Bool} {Q : α → Bool} {c xs : List Bool} {as : List α}
    (hxs : bitDecode (α := List α) xs = some as)
    (hPQ : ∀ b a, bitDecode b = some a → P c b = Q a)
    (hex : ∃ a ∈ as, Q a = true) :
    ∃ a ∈ as, Q a = true ∧ bitDecode (findRaw P c xs) = some a ∧
      (∀ f : List α → α, (∀ x xs', f (x :: xs') = if Q x then x else f xs') →
        a = f as) := by
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = some as at hxs
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hxs
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  have ex := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have hk : bs.length ≤ (bitEncode (stFind c false [] xs)).length + 1 := by
    have := Cslib.Complexity.PolynomialEncoding.blocks_length_le hb
    rw [length_bitEncode_bits]
    simp only [stFind, List.length_append, length_delimit]
    omega
  obtain ⟨f', hrun⟩ := stepFind_iterate P c ((bitEncode (stFind c false [] xs)).length + 1)
    bs false [] hk (fun _ => rfl)
  rw [← ex] at hrun
  unfold findRaw
  dsimp only
  rw [hrun]
  simp only [stFind, firstFrame_delimit, afterFrame_delimit, Bool.false_eq_true, ↓reduceIte]
  clear hxs hb hm ex hk f' hrun
  induction hf with
  | nil => simp at hex
  | cons hba hrest ih =>
    rename_i b a bs' as'
    rw [List.find?_cons, hPQ b a hba]
    by_cases hQa : Q a = true
    · refine ⟨a, by simp, hQa, by simpa [hQa] using hba, fun f hf => by rw [hf, ite_eq_left hQa]⟩
    · have hex' : ∃ a' ∈ as', Q a' = true := by
        obtain ⟨a', ha', hQa'⟩ := hex
        rcases List.mem_cons.mp ha' with rfl | ha'
        · exact absurd hQa' hQa
        · exact ⟨a', ha', hQa'⟩
      obtain ⟨a', ha', hQa', hdec, hf'⟩ := ih hex'
      refine ⟨a', List.mem_cons_of_mem _ ha', hQa', by simpa [hQa] using hdec,
        fun f hf => by rw [hf, ite_eq_right hQa]; exact hf' f hf⟩

private theorem polyFindRaw {P : List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s))
    {c xs : List Bool → List Bool} (hc : IsPolyTime c) (hxs : IsPolyTime xs) :
    IsPolyTime fun s => findRaw P (c s) (xs s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hc' := hF
  have hf := polyHead (hA.comp hF)
  have hr := (hA.comp hA).comp hF
  have hxs' := (hA.comp hA).comp hA
  have hPr : IsPolyTime fun s =>
      P (firstFrame s) (firstFrame (afterFrame (afterFrame (afterFrame s)))) := by
    have := (polyPack hc' (hxs'.comp hF)).comp hP
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using this
  have hstepRaw :=
    polyIte (hxs'.comp polyIsEmpty) polyId
      (polyIte (combine Bool.and (polyNotB hf) hPr)
        (polyPack hc' (polyPack (polyConst [true]) (polyPack (hxs'.comp hF) (hxs'.comp hA))))
        (polyPack hc' (polyPack (hf.comp isPolyTime_singleton) (polyPack hr (hxs'.comp hA)))))
  have hstep : IsPolyTime (stepFind P) :=
    polyOfEq hstepRaw fun s => by simp only [Function.comp_apply, stepFind, stFind]
  have hinit := polyPack hc (polyPack (polyConst [false]) (polyPack (polyConst []) hxs))
  have hraw := (hinit.comp (polyIterGuard 0 hstep)).comp (hA.comp (hA.comp hF))
  exact polyOfEq hraw fun s => by simp only [Function.comp_apply, findRaw, stFind]

/-! ### Problem-specific raw loops -/

/-! #### Exact rational sum equals 1 (`IsDistribution`) -/

private def stSum (target S D rem : List Bool) : List Bool :=
  padBox target S (padBox target D (delimit target ++ rem))

private def stepSum (s : List Bool) : List Bool :=
  let S := firstFrame s
  let s1 := afterFrame (afterFrame s)
  let D := firstFrame s1
  let s2 := afterFrame (afterFrame s1)
  let target := firstFrame s2
  let rem := afterFrame s2
  if rem.isEmpty then s
  else
    let q := firstFrame rem
    let a := firstFrame q
    let b := afterFrame q
    let S' := natAdd (natMul S b) (natMul a D)
    let D' := natMul D b
    stSum target S' D' (afterFrame rem)

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem size_pair_fst_le {b : List Bool} {q : ℕ × ℕ} (h : bitDecode b = some q) :
    q.1.size ≤ b.length := by
  obtain ⟨p, r, rfl, hp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  have e : decodeNat p = q.1 := Option.some.inj hp
  have hs := size_decodeNat_le p
  rw [e] at hs
  simp only [List.length_append, length_delimit]
  omega

private theorem size_pair_snd_le {b : List Bool} {q : ℕ × ℕ} (h : bitDecode b = some q) :
    q.2.size ≤ b.length := by
  obtain ⟨p, r, rfl, -, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  have e : decodeNat r = q.2 := Option.some.inj hr
  have hs := size_decodeNat_le r
  rw [e] at hs
  simp only [List.length_append, length_delimit]
  omega

private theorem stepSum_iterate (target : List Bool) (M : ℕ) (hM : 2 * M + 2 ≤ target.length) :
    ∀ (k : ℕ) (bs : List (List Bool)) (qs : List (ℕ × ℕ)) (S D j : ℕ),
      bs.length ≤ k →
      List.Forall₂ (fun b q => bitDecode b = some q) bs qs →
      (∀ q ∈ qs, 0 < q.2 ∧ q.1 ≤ q.2) →
      D ≤ 2 ^ (M - (qs.map fun q => q.2.size).sum) →
      (qs.map fun q => q.2.size).sum ≤ M →
      j + qs.length ≤ M →
      S ≤ (j + 1) * D →
      (guard 0 stepSum)^[k] (stSum target (encodeNat S) (encodeNat D) (bs.map delimit).flatten) =
        stSum target (encodeNat (sumSD qs (S, D)).1) (encodeNat (sumSD qs (S, D)).2) []
  | 0, bs, qs, S, D, j, hk, hf, _, _, _, _, _ => by
    rw [List.eq_nil_of_length_eq_zero (by omega : bs.length = 0)] at hf ⊢
    cases hf
    simp [sumSD]
  | k + 1, bs, qs, S, D, j, hk, hf, hq, hD, hsum, hj, hSD => by
    rw [Function.iterate_succ_apply]
    cases hf with
    | nil =>
      simp only [List.map_nil, List.flatten_nil]
      have hs : stepSum (stSum target (encodeNat S) (encodeNat D) []) =
          stSum target (encodeNat S) (encodeNat D) [] := by
        simp [stepSum, stSum]
      rw [guard_of (by rw [hs]; omega), hs]
      exact stepSum_iterate target M hM k [] [] S D j (by simp) .nil hq hD hsum hj hSD
    | cons hbq hrest =>
      rename_i b q bs' qs'
      have hne : (delimit b ++ (bs'.map delimit).flatten).isEmpty = false := by
        cases b <;> simp [delimit]
      obtain ⟨hb1, hb2⟩ := decode_pair_fields hbq
      have eq1 : decodeNat (firstFrame b) = q.1 := Option.some.inj hb1
      have eq2 : decodeNat (afterFrame b) = q.2 := Option.some.inj hb2
      have hq0 : 0 < q.2 ∧ q.1 ≤ q.2 := hq q (by simp)
      let S' := S * q.2 + q.1 * D
      let D' := D * q.2
      have hsum' : (qs'.map fun r => r.2.size).sum ≤ M := by
        simp only [List.map_cons, List.sum_cons] at hsum; omega
      have hD' : D' ≤ 2 ^ (M - (qs'.map fun r => r.2.size).sum) := by
        have h1 : q.2 ≤ 2 ^ q.2.size := (Nat.lt_size_self q.2).le
        have h2 := Nat.mul_le_mul hD h1
        rw [← pow_add] at h2
        have hexp : M - (q.2.size + (qs'.map fun r => r.2.size).sum) + q.2.size =
            M - (qs'.map fun r => r.2.size).sum := by
          simp only [List.map_cons, List.sum_cons] at hsum; omega
        simpa [D', List.map_cons, List.sum_cons, hexp] using h2
      have hSD' : S' ≤ (j + 1 + 1) * D' := by
        dsimp [S', D']
        have h1 := Nat.mul_le_mul_right q.2 hSD
        have h2 := Nat.mul_le_mul_right D hq0.2
        linarith
      have hpow_lt : ∀ n : ℕ, n + 1 < 2 ^ (n + 1) := by
        intro n
        induction n with
        | zero => decide
        | succ n ih => rw [pow_succ]; omega
      have szBound : ∀ {X Y t : ℕ}, Y ≤ 2 ^ M → t ≤ M → X ≤ (t + 1) * Y →
          (encodeNat X).length ≤ target.length ∧ (encodeNat Y).length ≤ target.length := by
        intro X Y t hY ht hXY
        rw [BinaryNatEncoding.length_encodeNat, BinaryNatEncoding.length_encodeNat]
        have hYlt : Y < 2 ^ (2 * M + 2) :=
          hY.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
        have hXlt : X < 2 ^ (2 * M + 2) := by
          have h1 : t + 1 < 2 ^ (M + 1) :=
            (Nat.add_le_add_right ht 1).trans_lt (hpow_lt M)
          have h2 : (t + 1) * Y < 2 ^ (M + 1) * 2 ^ M :=
            Nat.mul_lt_mul_of_lt_of_le h1 hY (Nat.pow_pos (by decide))
          rw [← pow_add] at h2
          exact (hXY.trans_lt h2).trans (Nat.pow_lt_pow_right (by decide) (by omega))
        exact ⟨(Nat.size_le.mpr hXlt).trans hM, (Nat.size_le.mpr hYlt).trans hM⟩
      have hDleM : D ≤ 2 ^ M := hD.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
      have hD'leM : D' ≤ 2 ^ M := hD'.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
      obtain ⟨hSsz, hDsz⟩ := szBound hDleM (by simp at hj; omega) hSD
      obtain ⟨hS'sz, hD'sz⟩ := szBound hD'leM (by simp at hj; omega) hSD'
      have hs : stepSum (stSum target (encodeNat S) (encodeNat D)
          (delimit b ++ (bs'.map delimit).flatten)) =
          stSum target (encodeNat S') (encodeNat D') (bs'.map delimit).flatten := by
        simp only [stepSum, stSum, firstFrame_padBox, afterFrame_afterFrame_padBox,
          firstFrame_delimit, afterFrame_delimit, hne, Bool.false_eq_true, ↓reduceIte,
          natMul_eq, natAdd_eq, decode_encodeNat, eq1, eq2, S', D']
      have hlen : (stepSum (stSum target (encodeNat S) (encodeNat D)
          (delimit b ++ (bs'.map delimit).flatten))).length ≤
          (stSum target (encodeNat S) (encodeNat D)
            (delimit b ++ (bs'.map delimit).flatten)).length + 0 := by
        rw [hs]
        simp only [stSum, length_padBox _ hSsz, length_padBox _ hDsz,
          length_padBox _ hS'sz, length_padBox _ hD'sz, List.length_append, length_delimit]
        omega
      simp only [List.map_cons, List.flatten_cons, sumSD]
      rw [guard_of hlen, hs]
      exact stepSum_iterate target M hM k bs' qs' S' D' (j + 1) (by simp at hk; omega) hrest
        (fun r hr => hq r (by simp [hr])) hD' hsum' (by simp at hj; omega) hSD'

private def sumFin (θ : List Bool) : List Bool :=
  let target := θ ++ (θ ++ [false, false])
  let init := stSum target [true] [true] θ
  (guard 0 stepSum)^[(bitEncode init).length + 1] init

/-- Raw check that the fractions in `θ` sum to `1`. -/
private def sumEqOneRaw (θ : List Bool) : Bool :=
  let fin := sumFin θ
  let S := firstFrame fin
  let D := firstFrame (afterFrame (afterFrame fin))
  decide (decodeNat S = decodeNat (natAdd D D))

private theorem sumEqOneRaw_eq {θ : List Bool} {qs : List (ℕ × ℕ)}
    (hθ : bitDecode (α := List (ℕ × ℕ)) θ = some qs)
    (hq : ∀ q ∈ qs, 0 < q.2 ∧ q.1 ≤ q.2) :
    sumEqOneRaw θ = decide ((sumSD qs (1, 1)).1 = (sumSD qs (1, 1)).2 + (sumSD qs (1, 1)).2) := by
  have hsum : (qs.map fun q => q.2.size).sum ≤ θ.length :=
    sum_le_of_decode (fun q => q.2.size) (fun _ _ h => size_pair_snd_le h) hθ
  have hqlen : qs.length ≤ θ.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hθ
  change (undelimitBlocks θ).bind (List.mapM bitDecode) = some qs at hθ
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hθ
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  have ex := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have hk : bs.length ≤
      (bitEncode (stSum (θ ++ (θ ++ [false, false])) [true] [true] θ)).length + 1 := by
    have := Cslib.Complexity.PolynomialEncoding.blocks_length_le hb
    rw [length_bitEncode_bits]
    simp only [stSum, padBox, List.length_append, length_delimit]
    omega
  have hrun := stepSum_iterate (θ ++ (θ ++ [false, false])) θ.length (by simp; omega)
    ((bitEncode (stSum (θ ++ (θ ++ [false, false])) [true] [true] θ)).length + 1)
    bs qs 1 1 0 hk hf hq
    (Nat.one_le_pow _ _ (by decide)) hsum (by omega) (by simp)
  rw [← ex] at hrun
  have hfin : sumFin θ = stSum (θ ++ (θ ++ [false, false]))
      (encodeNat (sumSD qs (1, 1)).1) (encodeNat (sumSD qs (1, 1)).2) [] := hrun
  simp only [sumEqOneRaw, hfin, stSum, firstFrame_padBox, afterFrame_afterFrame_padBox,
    natAdd_eq, decode_encodeNat]

private theorem polySumEqOneRaw {θ : List Bool → List Bool} (hθ : IsPolyTime θ) :
    IsPolyTime fun s => sumEqOneRaw (θ s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hS := hF
  have hs1 := hA.comp hA
  have hD := hs1.comp hF
  have hs2 := hs1.comp (hA.comp hA)
  have ht := hs2.comp hF
  have hrem := hs2.comp hA
  have hq := hrem.comp hF
  have hS' := polyNatAdd (polyNatMul hS (hq.comp hA)) (polyNatMul (hq.comp hF) hD)
  have hD' := polyNatMul hD (hq.comp hA)
  have hstepRaw :=
    polyIte (hrem.comp polyIsEmpty) polyId
      (polyPadBox ht hS' (polyPadBox ht hD' (polyPack ht (hrem.comp hA))))
  have hstep : IsPolyTime stepSum :=
    polyOfEq hstepRaw fun s => by simp only [Function.comp_apply, stepSum, stSum]
  have htarget := polyAppend hθ (polyAppend hθ (polyConst [false, false]))
  have hinit := polyPadBox htarget (polyConst [true])
    (polyPadBox htarget (polyConst [true]) (polyPack htarget hθ))
  have hfin : IsPolyTime fun s => sumFin (θ s) :=
    polyOfEq (hinit.comp (polyIterGuard 0 hstep)) fun s => by
      simp only [Function.comp_apply, sumFin, stSum]
  have hraw :=
    polyNatEq (hfin.comp hF) (polyNatAdd (hfin.comp (hs1.comp hF)) (hfin.comp (hs1.comp hF)))
  exact polyOfEq hraw fun s => by simp only [Function.comp_apply, sumEqOneRaw]

/-! #### Table size check (`v.2.length = d ^ v.1.length`) -/

private def stPow (rows acc D parents : List Bool) : List Bool :=
  padBox rows acc (delimit D ++ (delimit rows ++ parents))

private def stepPow (s : List Bool) : List Bool :=
  let acc := firstFrame s
  let s1 := afterFrame (afterFrame s)
  let D := firstFrame s1
  let rows := firstFrame (afterFrame s1)
  let parents := afterFrame (afterFrame s1)
  if parents.isEmpty then s
  else
    let prod := natMul acc D
    let acc' := if frameLt prod rows || frameCountEq prod rows then prod else []
    stPow rows acc' D (afterFrame parents)

private theorem nat_size_le_self (n : ℕ) : n.size ≤ n := by
  have h : n < 2 ^ n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  exact Nat.size_le.mpr h

private theorem stepPow_iterate {D R : List Bool} {rows : List (List ℕ × List (ℕ × ℕ))}
    (hR : bitDecode R = some rows) (hRpos : 0 < rows.length) :
    ∀ (k : ℕ) (bs : List (List Bool)) (ps : List ℕ) (acc : ℕ),
      bs.length ≤ k →
      List.Forall₂ (fun b a => bitDecode b = some a) bs ps →
      acc ≤ rows.length →
      (guard 0 stepPow)^[k] (stPow R (encodeNat acc) D (bs.map delimit).flatten) =
        stPow R (encodeNat (powCap (decodeNat D) rows.length ps acc)) D []
  | 0, bs, ps, acc, hk, hf, _ => by
    rw [List.eq_nil_of_length_eq_zero (by omega : bs.length = 0)] at hf ⊢
    cases hf
    simp [powCap]
  | k + 1, bs, ps, acc, hk, hf, hacc => by
    rw [Function.iterate_succ_apply]
    cases hf with
    | nil =>
      simp only [List.map_nil, List.flatten_nil]
      have hs : stepPow (stPow R (encodeNat acc) D []) = stPow R (encodeNat acc) D [] := by
        simp [stepPow, stPow]
      rw [guard_of (by rw [hs]; omega), hs]
      exact stepPow_iterate hR hRpos k [] [] acc (by simp) .nil hacc
    | @cons b a bs' ps' _ hrest =>
      have hne : (delimit b ++ (bs'.map delimit).flatten).isEmpty = false := by
        cases b <;> simp [delimit]
      have hRlen : rows.length ≤ R.length :=
        Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hR
      let prod := acc * decodeNat D
      let acc' := if prod ≤ rows.length then prod else 0
      have hacc'_le : acc' ≤ rows.length := by
        dsimp [acc']; split <;> omega
      have hsz : (encodeNat acc).length ≤ R.length := by
        rw [BinaryNatEncoding.length_encodeNat]
        exact (nat_size_le_self acc).trans (hacc.trans hRlen)
      have hsz' : (encodeNat acc').length ≤ R.length := by
        rw [BinaryNatEncoding.length_encodeNat]
        exact (nat_size_le_self acc').trans (hacc'_le.trans hRlen)
      have hcond : (frameLt (encodeNat (acc * decodeNat D)) R ||
          frameCountEq (encodeNat (acc * decodeNat D)) R) =
          decide (acc * decodeNat D ≤ rows.length) := by
        rw [frameLt_decode hR, frameCountEq_decode hR, decode_encodeNat]
        rw [Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        omega
      have hs : stepPow (stPow R (encodeNat acc) D (delimit b ++ (bs'.map delimit).flatten)) =
          stPow R (encodeNat acc') D (bs'.map delimit).flatten := by
        simp only [stepPow, stPow, firstFrame_padBox, afterFrame_afterFrame_padBox,
          firstFrame_delimit, afterFrame_delimit, hne, Bool.false_eq_true, ↓reduceIte,
          natMul_eq, decode_encodeNat, hcond]
        by_cases hle : acc * decodeNat D ≤ rows.length
        · simp [acc', prod, hle]
        · simp [acc', prod, hle]; rfl
      have hlen : (stepPow (stPow R (encodeNat acc) D
          (delimit b ++ (bs'.map delimit).flatten))).length ≤
          (stPow R (encodeNat acc) D (delimit b ++ (bs'.map delimit).flatten)).length + 0 := by
        rw [hs]
        simp only [stPow, length_padBox _ hsz, length_padBox _ hsz', List.length_append,
          length_delimit]
        omega
      simp only [List.map_cons, List.flatten_cons, powCap]
      rw [guard_of hlen, hs]
      exact stepPow_iterate hR hRpos k bs' ps' acc' (by simp at hk; omega) hrest hacc'_le

private def powCountEqRaw (D parents rows : List Bool) : Bool :=
  !rows.isEmpty &&
    let init := stPow rows [true] D parents
    frameCountEq (firstFrame ((guard 0 stepPow)^[(bitEncode init).length + 1] init)) rows

private theorem powCountEqRaw_eq {D P R : List Bool} {parents : List ℕ}
    {rows : List (List ℕ × List (ℕ × ℕ))}
    (hP : bitDecode P = some parents) (hR : bitDecode R = some rows) :
    powCountEqRaw D P R =
      (decide (0 < rows.length) &&
        decide (powCap (decodeNat D) rows.length parents 1 = rows.length)) := by
  by_cases hpos : 0 < rows.length
  · have hRne : R.isEmpty = false := by
      have hlen := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hR
      cases hRe : R with
      | nil => rw [hRe, List.length_nil] at hlen; omega
      | cons _ _ => rfl
    change (undelimitBlocks P).bind (List.mapM bitDecode) = some parents at hP
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hP
    have hf := List.mapM_eq_some_iff_forall₂.mp hm
    have ex := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
    have hk : bs.length ≤ (bitEncode (stPow R [true] D P)).length + 1 := by
      have := Cslib.Complexity.PolynomialEncoding.blocks_length_le hb
      rw [length_bitEncode_bits]
      simp only [stPow, padBox, List.length_append, length_delimit]
      omega
    have hrun := stepPow_iterate (D := D) hR hpos
      ((bitEncode (stPow R [true] D P)).length + 1) bs parents 1 hk hf hpos
    rw [← ex] at hrun
    have hrun' : (guard 0 stepPow)^[(bitEncode (stPow R [true] D P)).length + 1]
        (stPow R [true] D P) =
        stPow R (encodeNat (powCap (decodeNat D) rows.length parents 1)) D [] := hrun
    unfold powCountEqRaw
    dsimp only
    rw [hRne, hrun']
    simp only [stPow, firstFrame_padBox, frameCountEq_decode hR, decode_encodeNat,
      Bool.not_false, Bool.true_and, hpos, decide_true]
    exact decide_eq_decide.mpr eq_comm
  · have hnil : rows = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    have hRe : R = [] := by
      change (undelimitBlocks R).bind (List.mapM bitDecode) = some [] at hR
      obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hR
      have hl := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some bitDecode hm
      have hbs : bs = [] := List.eq_nil_of_length_eq_zero hl.symm
      rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, hbs]
      rfl
    simp [powCountEqRaw, hRe]

private theorem polyPowCountEqRaw {D P R : List Bool → List Bool}
    (hD : IsPolyTime D) (hP : IsPolyTime P) (hR : IsPolyTime R) :
    IsPolyTime fun s => powCountEqRaw (D s) (P s) (R s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hacc := hF
  have hs1 := hA.comp hA
  have hD' := hs1.comp hF
  have hR' := (hs1.comp hA).comp hF
  have hP' := (hs1.comp hA).comp hA
  have hprod := polyNatMul hacc hD'
  have hacc' := polyIte (combine Bool.or (polyFrameLt hprod hR') (polyFrameCountEq hprod hR'))
    hprod (polyConst [])
  have hstepRaw :=
    polyIte (hP'.comp polyIsEmpty) polyId
      (polyPadBox hR' hacc' (polyPack hD' (polyPack hR' (hP'.comp hA))))
  have hstep : IsPolyTime stepPow :=
    polyOfEq hstepRaw fun s => by simp only [Function.comp_apply, stepPow, stPow]
  have hinit := polyPadBox hR (polyConst [true]) (polyPack hD (polyPack hR hP))
  have hraw := combine Bool.and (polyNotB (hR.comp polyIsEmpty))
    (polyFrameCountEq ((hinit.comp (polyIterGuard 0 hstep)).comp hF) hR)
  exact polyOfEq hraw fun s => by simp only [Function.comp_apply, powCountEqRaw, stPow]

/-! #### Raw node check and loop over nodes -/

private def fracOkRaw (_ q : List Bool) : Bool :=
  !(afterFrame q).isEmpty && !decide (decodeNat (afterFrame q) < decodeNat (firstFrame q))

private def isDistRaw (D θ : List Bool) : Bool :=
  frameCountEq D θ && allF fracOkRaw [] θ && sumEqOneRaw θ

private def rowOkRaw (c row : List Bool) : Bool :=
  all2 (fun _ _ _ => true) [] (firstFrame row) (afterFrame c) &&
    allF (fun D a => decide (decodeNat a < decodeNat D)) (firstFrame c) (firstFrame row) &&
    isDistRaw (firstFrame c) (afterFrame row)

private def isNodeRaw (D k v : List Bool) : Bool :=
  nodupRaw (fun a b => decide (decodeNat a = decodeNat b)) (firstFrame v) &&
    allF (fun k j => decide (decodeNat j < decodeNat k)) k (firstFrame v) &&
    nodupRaw (fun r₁ r₂ =>
      all2 (fun _ a b => decide (decodeNat a = decodeNat b)) [] (firstFrame r₁) (firstFrame r₂))
      (afterFrame v) &&
    powCountEqRaw D (firstFrame v) (afterFrame v) &&
    allF rowOkRaw (delimit D ++ firstFrame v) (afterFrame v)

private theorem isDistRaw_eq {D θ : List Bool} {qs : List (ℕ × ℕ)} (hθ : bitDecode θ = some qs) :
    isDistRaw D θ = isDistBool (decodeNat D) qs := by
  simp only [isDistRaw, isDistBool, frameCountEq_decode hθ]
  have hall : allF fracOkRaw [] θ = qs.all (fun q => decide (0 < q.2) && decide (q.1 ≤ q.2)) := by
    refine allF_decode hθ fun b q hb => ?_
    obtain ⟨hb1, hb2⟩ := decode_pair_fields hb
    have e1 : decodeNat (firstFrame b) = q.1 := Option.some.inj hb1
    have e2 : decodeNat (afterFrame b) = q.2 := Option.some.inj hb2
    simp only [fracOkRaw, not_isEmpty_eq_decide_pos e2, e1, e2]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  rw [hall]
  by_cases hq : qs.all (fun q => decide (0 < q.2) && decide (q.1 ≤ q.2)) = true
  · rw [hq, sumEqOneRaw_eq hθ]
    simpa [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hq
  · have hqf : qs.all (fun q => decide (0 < q.2) && decide (q.1 ≤ q.2)) = false :=
      Bool.eq_false_iff.mpr hq
    simp [hqf]

private theorem list_eq_iff_zip {α : Type} [DecidableEq α] (l₁ l₂ : List α) :
    (decide (l₁.length = l₂.length) && (l₁.zip l₂).all fun p => decide (p.1 = p.2)) =
      decide (l₁ = l₂) := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp
    | cons b l₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.all_cons,
        List.cons.injEq]
      by_cases hab : a = b
      · subst hab; simpa using ih l₂
      · simp [hab]

private theorem isNodeRaw_eq {D k v : List Bool} {node : Node} (hv : bitDecode v = some node) :
    isNodeRaw D k v = isNodeBool (decodeNat D) (decodeNat k) node := by
  obtain ⟨hP, hR⟩ := decode_pair_fields hv
  have hn1 : nodupRaw (fun a b => decide (decodeNat a = decodeNat b)) (firstFrame v) =
      nodupBool (fun a b => decide (a = b)) node.1 :=
    nodupRaw_decode hP fun _ _ _ _ h1 h2 => by
      rw [Option.some.inj h1, Option.some.inj h2]
  have hj : allF (fun k j => decide (decodeNat j < decodeNat k)) k (firstFrame v) =
      node.1.all (fun j => decide (j < decodeNat k)) :=
    allF_decode hP fun _ _ h => by rw [Option.some.inj h]
  have hn2 : nodupRaw (fun r₁ r₂ =>
      all2 (fun _ a b => decide (decodeNat a = decodeNat b)) [] (firstFrame r₁) (firstFrame r₂))
      (afterFrame v) = nodupBool (fun r₁ r₂ => decide (r₁.1 = r₂.1)) node.2 :=
    nodupRaw_decode hR fun b₁ b₂ r₁ r₂ h1 h2 => by
      obtain ⟨h11, -⟩ := decode_pair_fields h1
      obtain ⟨h21, -⟩ := decode_pair_fields h2
      rw [all2_decode h11 h21 (fun _ _ _ _ ha hb => by rw [Option.some.inj ha, Option.some.inj hb]),
        list_eq_iff_zip]
  have hpow := powCountEqRaw_eq (D := D) hP hR
  have hrows : allF rowOkRaw (delimit D ++ firstFrame v) (afterFrame v) =
      node.2.all fun row =>
        decide (row.1.length = node.1.length) &&
        row.1.all (fun a => decide (a < decodeNat D)) &&
        isDistBool (decodeNat D) row.2 := by
    refine allF_decode hR fun b row hb => ?_
    obtain ⟨h1, h2⟩ := decode_pair_fields hb
    have hlen : all2 (fun _ _ _ => true) [] (firstFrame b) (firstFrame v) =
        decide (row.1.length = node.1.length) := by
      rw [all2_decode (P := fun _ _ _ => true) (Q := fun _ _ => true) h1 hP
        (fun _ _ _ _ _ _ => rfl)]
      simp
    have hbd : allF (fun D a => decide (decodeNat a < decodeNat D)) D (firstFrame b) =
        row.1.all (fun a => decide (a < decodeNat D)) :=
      allF_decode h1 fun _ _ h => by rw [Option.some.inj h]
    simp only [rowOkRaw, firstFrame_delimit, afterFrame_delimit, hlen, hbd, isDistRaw_eq h2]
  simp only [isNodeRaw, isNodeBool, hn1, hj, hn2, hpow, hrows, Bool.and_assoc]

private def stNodes (v : Bool) (D k nodes : List Bool) : List Bool :=
  delimit [v] ++ (delimit D ++ (delimit k ++ nodes))

private def stepNodes (s : List Bool) : List Bool :=
  let v := (firstFrame s).headD false
  let D := firstFrame (afterFrame s)
  let k := firstFrame (afterFrame (afterFrame s))
  let nodes := afterFrame (afterFrame (afterFrame s))
  if nodes.isEmpty then s
  else stNodes (v && isNodeRaw D k (firstFrame nodes)) D (natAdd k [true]) (afterFrame nodes)

private theorem size_succ_le (n : ℕ) : (n + 1).size ≤ n.size + 1 := by
  have h : n + 1 < 2 ^ (n.size + 1) := by
    rw [pow_succ]
    have := Nat.lt_size_self n
    have := Nat.one_le_pow n.size 2 (by decide)
    omega
  exact Nat.size_le.mpr h

private theorem stepNodes_iterate (D : List Bool) :
    ∀ (t : ℕ) (bs : List (List Bool)) (vs : List Node) (k : ℕ) (v : Bool),
      bs.length ≤ t →
      List.Forall₂ (fun b a => bitDecode b = some a) bs vs →
      (guard 2 stepNodes)^[t] (stNodes v D (encodeNat k) (bs.map delimit).flatten) =
        stNodes (v && nodesOkBool (decodeNat D) k vs) D (encodeNat (k + vs.length)) []
  | 0, bs, vs, k, v, ht, hf => by
    rw [List.eq_nil_of_length_eq_zero (by omega : bs.length = 0)] at hf ⊢
    cases hf
    simp [nodesOkBool]
  | t + 1, bs, vs, k, v, ht, hf => by
    rw [Function.iterate_succ_apply]
    cases hf with
    | nil =>
      simp only [List.map_nil, List.flatten_nil]
      have hs : stepNodes (stNodes v D (encodeNat k) []) = stNodes v D (encodeNat k) [] := by
        simp [stepNodes, stNodes]
      rw [guard_of (by rw [hs]; omega), hs]
      exact stepNodes_iterate D t [] [] k v (by simp) .nil
    | cons hbv hrest =>
      rename_i b node bs' vs'
      have hne : (delimit b ++ (bs'.map delimit).flatten).isEmpty = false := by
        cases b <;> simp [delimit]
      have h1 : decodeNat [true] = 1 := rfl
      have hnr : isNodeRaw D (encodeNat k) b = isNodeBool (decodeNat D) k node := by
        rw [isNodeRaw_eq hbv, decode_encodeNat]
      have hs : stepNodes (stNodes v D (encodeNat k) (delimit b ++ (bs'.map delimit).flatten)) =
          stNodes (v && isNodeBool (decodeNat D) k node) D (encodeNat (k + 1))
            (bs'.map delimit).flatten := by
        simp only [stepNodes, stNodes, firstFrame_delimit, afterFrame_delimit, List.headD_cons,
          hne, Bool.false_eq_true, ↓reduceIte, hnr, natAdd_eq, decode_encodeNat, h1]
      have hlen : (stepNodes (stNodes v D (encodeNat k)
          (delimit b ++ (bs'.map delimit).flatten))).length ≤
          (stNodes v D (encodeNat k) (delimit b ++ (bs'.map delimit).flatten)).length + 2 := by
        rw [hs]
        simp only [stNodes, List.length_append, length_delimit, List.length_singleton,
          BinaryNatEncoding.length_encodeNat]
        have := size_succ_le k
        omega
      simp only [List.map_cons, List.flatten_cons, nodesOkBool]
      rw [guard_of hlen, hs, stepNodes_iterate D t bs' vs' (k + 1) _ (by simp at ht; omega) hrest]
      simp [Bool.and_assoc, Nat.add_assoc, Nat.add_comm 1]

private def nodesOkRaw (D nodes : List Bool) : Bool :=
  (firstFrame ((guard 2 stepNodes)^[(bitEncode (stNodes true D [] nodes)).length + 1]
    (stNodes true D [] nodes))).headD false

private theorem nodesOkRaw_eq {D nodesRaw : List Bool} {nodes : List Node}
    (hnodes : bitDecode nodesRaw = some nodes) :
    nodesOkRaw D nodesRaw = nodesOkBool (decodeNat D) 0 nodes := by
  change (undelimitBlocks nodesRaw).bind (List.mapM bitDecode) = some nodes at hnodes
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hnodes
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  have ex := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have hk : bs.length ≤ (bitEncode (stNodes true D [] nodesRaw)).length + 1 := by
    have := Cslib.Complexity.PolynomialEncoding.blocks_length_le hb
    rw [length_bitEncode_bits]
    simp only [stNodes, List.length_append, length_delimit]
    omega
  have hrun := stepNodes_iterate D ((bitEncode (stNodes true D [] nodesRaw)).length + 1)
    bs nodes 0 true hk hf
  rw [← ex] at hrun
  have hrun' : (guard 2 stepNodes)^[(bitEncode (stNodes true D [] nodesRaw)).length + 1]
      (stNodes true D [] nodesRaw) =
      stNodes (true && nodesOkBool (decodeNat D) 0 nodes) D (encodeNat (0 + nodes.length)) [] :=
    hrun
  unfold nodesOkRaw
  rw [hrun']
  simp [stNodes]

private theorem polyNodesOkRaw {D nodes : List Bool → List Bool}
    (hD : IsPolyTime D) (hnodes : IsPolyTime nodes) :
    IsPolyTime fun s => nodesOkRaw (D s) (nodes s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hfrac : IsPolyTime fun s => fracOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB ((hA.comp hA).comp polyIsEmpty))
      (polyNotB (polyNatLt (hA.comp hA) (hA.comp hF)))
  have hdist : IsPolyTime fun s => isDistRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyFrameCountEq hF hA)
      (polyAllF hfrac (polyConst []) hA)) (polySumEqOneRaw hA)
  have hrow : IsPolyTime fun s => rowOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and
      (polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true])) (polyConst [])
        (hA.comp hF) (hF.comp hA))
      (polyAllF (P := fun D a => decide (decodeNat a < decodeNat D)) (polyNatLt hA hF)
        (hF.comp hF) (hA.comp hF)))
      (polyOfEq ((polyPack (hF.comp hF) (hA.comp hA)).comp hdist) fun s => by
        simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit])
  have hlistEq : IsPolyTime fun s =>
      all2 (fun _ a b => decide (decodeNat a = decodeNat b)) []
        (firstFrame (firstFrame s)) (firstFrame (afterFrame s)) :=
    polyAll2 (P := fun _ a b => decide (decodeNat a = decodeNat b))
      (polyNatEq (hA.comp hF) (hA.comp hA)) (polyConst []) (hF.comp hF) (hA.comp hF)
  have hnode : IsPolyTime fun s => isNodeRaw (firstFrame (afterFrame s))
      (firstFrame (afterFrame (afterFrame s)))
      (firstFrame (afterFrame (afterFrame (afterFrame s)))) := by
    have hD' := hA.comp hF
    have hk' := (hA.comp hA).comp hF
    have hv' := ((hA.comp hA).comp hA).comp hF
    exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNodupRaw (polyNatEq hF hA) (hv'.comp hF))
      (polyAllF (P := fun k j => decide (decodeNat j < decodeNat k))
        (polyNatLt hA hF) hk' (hv'.comp hF)))
      (polyNodupRaw hlistEq (hv'.comp hA)))
      (polyPowCountEqRaw hD' (hv'.comp hF) (hv'.comp hA)))
      (polyAllF hrow (polyPack hD' (hv'.comp hF)) (hv'.comp hA))
  have hstepRaw := by
    have hv := polyHead hF
    have hD' := hA.comp hF
    have hk' := (hA.comp hA).comp hF
    have hns := (hA.comp hA).comp hA
    exact polyIte (hns.comp polyIsEmpty) polyId
      (polyPack ((combine Bool.and hv hnode).comp isPolyTime_singleton)
        (polyPack hD' (polyPack (polyNatAdd hk' (polyConst [true])) (hns.comp hA))))
  have hstep : IsPolyTime stepNodes :=
    polyOfEq hstepRaw fun s => by simp only [Function.comp_apply, stepNodes, stNodes]
  have hinit := polyPack (polyConst [true]) (polyPack hD (polyPack (polyConst []) hnodes))
  have hraw := (hinit.comp (polyIterGuard 2 hstep)).comp (polyHead hF)
  exact polyOfEq hraw fun s => by simp only [Function.comp_apply, nodesOkRaw, stNodes]

/-! #### Joint probability product and threshold check -/

private def rowMatchesRaw (c row : List Bool) : Bool :=
  all2 (fun W j a => decide (decodeNat (frameAt j W) = decodeNat a))
    (firstFrame c) (afterFrame c) (firstFrame row)

private def stJoint (target A B W nodesRem wRem : List Bool) : List Bool :=
  padBox target A (padBox target B
    (delimit target ++ (delimit W ++ (delimit nodesRem ++ wRem))))

private def stepJoint (s : List Bool) : List Bool :=
  let A := firstFrame s
  let s1 := afterFrame (afterFrame s)
  let B := firstFrame s1
  let s2 := afterFrame (afterFrame s1)
  let target := firstFrame s2
  let s3 := afterFrame s2
  let W := firstFrame s3
  let s4 := afterFrame s3
  let nodesRem := firstFrame s4
  let wRem := afterFrame s4
  if nodesRem.isEmpty || wRem.isEmpty then s
  else
    let v := firstFrame nodesRem
    let xk := firstFrame wRem
    let row := findRaw rowMatchesRaw (delimit W ++ firstFrame v) (afterFrame v)
    let frac := frameAt xk (afterFrame row)
    let A' := natMul A (firstFrame frac)
    let B' := natMul B (afterFrame frac)
    stJoint target A' B' W (afterFrame nodesRem) (afterFrame wRem)

private theorem mem_size_le_of_decode {α : Type} [BitstringEncoding α] (f : α → ℕ)
    (hf : ∀ b a, bitDecode b = some a → f a ≤ b.length)
    {x : List Bool} {as : List α} (h : bitDecode (α := List α) x = some as)
    {a : α} (ha : a ∈ as) : f a ≤ x.length := by
  have hsum := sum_le_of_decode f hf h
  exact (List.le_sum_of_mem (List.mem_map_of_mem ha)).trans hsum

private theorem node_frac_size_le {b : List Bool} {v : Node} (hv : bitDecode b = some v)
    {row : List ℕ × List (ℕ × ℕ)} (hrow : row ∈ v.2) {q : ℕ × ℕ} (hq : q ∈ row.2) :
    q.1.size ≤ b.length ∧ q.2.size ≤ b.length := by
  obtain ⟨p, r, rfl, -, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hv
  have hrow_le : ∀ (f : (ℕ × ℕ) → ℕ), (∀ bq q', bitDecode bq = some q' → f q' ≤ bq.length) →
      f q ≤ r.length := by
    intro f hf
    have h1 : f q ≤ (fun rw : List ℕ × List (ℕ × ℕ) => if rw = row then f q else 0) row := by
      simp
    refine h1.trans (mem_size_le_of_decode (fun rw => if rw = row then f q else 0) ?_ hr hrow)
    intro brw rw hbrw
    split
    · rename_i heq
      subst heq
      obtain ⟨p2, r2, rfl, -, hr2⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hbrw
      have h2 := mem_size_le_of_decode f hf hr2 hq
      simp only [List.length_append, length_delimit]
      omega
    · exact Nat.zero_le _
  have h1 := hrow_le (fun q => q.1.size) (fun _ _ h => size_pair_fst_le h)
  have h2 := hrow_le (fun q => q.2.size) (fun _ _ h => size_pair_snd_le h)
  simp only [List.length_append, length_delimit]
  omega

private theorem rowMatchesRaw_eq {W P_raw b : List Bool} {xs parents : List ℕ}
    {row : List ℕ × List (ℕ × ℕ)} (hW : bitDecode W = some xs)
    (hP : bitDecode P_raw = some parents) (hb : bitDecode b = some row) :
    rowMatchesRaw (delimit W ++ P_raw) b = rowMatches xs parents row := by
  obtain ⟨hbr1, -⟩ := decode_pair_fields hb
  simp only [rowMatchesRaw, firstFrame_delimit, afterFrame_delimit, rowMatches]
  exact all2_decode
    (P := fun W j a => decide (decodeNat (frameAt j W) = decodeNat a))
    (Q := fun j a => decide (xs.getD j 0 = a)) hP hbr1 fun jb ab j a hjb hab => by
      rw [decodeNat_frameAt_eq_getD hW, Option.some.inj hjb, Option.some.inj hab]

private theorem stepJoint_iterate (target W : List Bool) (d n : ℕ) (xs : List ℕ)
    (hW : bitDecode W = some xs) (hxlen : xs.length = n) (hxB : ∀ a ∈ xs, a < d)
    (M : ℕ) (hM : M + 1 ≤ target.length) :
    ∀ (k : ℕ) (bns bws : List (List Bool)) (vs : List Node) (xks : List ℕ) (A B : ℕ),
      bns.length ≤ k →
      List.Forall₂ (fun b v => bitDecode b = some v) bns vs →
      List.Forall₂ (fun b a => bitDecode b = some a) bws xks →
      vs.length = xks.length →
      (∀ v ∈ vs, ∃ j < n, IsNode d j v) →
      (∀ a ∈ xks, a < d) →
      A ≤ 2 ^ (M - (bns.map List.length).sum) →
      B ≤ 2 ^ (M - (bns.map List.length).sum) →
      (bns.map List.length).sum ≤ M →
      (guard 0 stepJoint)^[k] (stJoint target (encodeNat A) (encodeNat B) W
          (bns.map delimit).flatten (bws.map delimit).flatten) =
        stJoint target (encodeNat (jointProd xs vs xks (A, B)).1)
          (encodeNat (jointProd xs vs xks (A, B)).2) W [] []
  | 0, bns, bws, vs, xks, A, B, hk, hfn, hfw, hlen, _, _, _, _, _ => by
    rw [List.eq_nil_of_length_eq_zero (by omega : bns.length = 0)] at hfn ⊢
    cases hfn
    have hx0 : xks = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hx0
    cases hfw
    simp [jointProd]
  | k + 1, bns, bws, vs, xks, A, B, hk, hfn, hfw, hlen, hvs, hxks, hA, hB, hsum => by
    rw [Function.iterate_succ_apply]
    cases hfn with
    | nil =>
      have hx0 : xks = [] := List.eq_nil_of_length_eq_zero hlen.symm
      subst hx0
      cases hfw
      simp only [List.map_nil, List.flatten_nil]
      have hs : stepJoint (stJoint target (encodeNat A) (encodeNat B) W [] []) =
          stJoint target (encodeNat A) (encodeNat B) W [] [] := by
        simp [stepJoint, stJoint]
      rw [guard_of (by rw [hs]; omega), hs]
      exact stepJoint_iterate target W d n xs hW hxlen hxB M hM k [] [] [] [] A B
        (by simp) .nil .nil rfl hvs hxks hA hB hsum
    | cons hbv hrestN =>
      rename_i bn v bns' vs'
      cases hfw with
      | nil => simp at hlen
      | cons hbx hrestW =>
        rename_i bw xk bws' xks'
        have hne1 : (delimit bn ++ (bns'.map delimit).flatten).isEmpty = false := by
          cases bn <;> simp [delimit]
        have hne2 : (delimit bw ++ (bws'.map delimit).flatten).isEmpty = false := by
          cases bw <;> simp [delimit]
        obtain ⟨j, hjn, hvnode⟩ := hvs v (by simp)
        have hxk_lt : xk < d := hxks xk (by simp)
        have exk : decodeNat bw = xk := Option.some.inj hbx
        obtain ⟨hP, hR⟩ := decode_pair_fields hbv
        have hjlt : ∀ r ∈ v.1, r < xs.length := fun r hr => by
          rw [hxlen]; exact (hvnode.2.1 r hr).trans hjn
        let u := v.1.map fun r => xs.getD r 0
        have hu_len : u.length = v.1.length := by simp [u]
        have hu_bound : ∀ a ∈ u, a < d := by
          intro a ha
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
          rw [List.getD_eq_getElem _ _ (hjlt r hr)]
          exact hxB _ (List.getElem_mem _)
        obtain ⟨r₀, hr₀, hr₀u⟩ := exists_row_of_isNode hvnode hu_len hu_bound
        have hex : ∃ r ∈ v.2, rowMatches xs v.1 r = true :=
          ⟨r₀, hr₀, (rowMatches_eq_true_iff xs v.1 r₀).mpr hr₀u⟩
        obtain ⟨row', hrow'mem, -, hfindDec, hfindEq⟩ :=
          findRaw_decode hR (fun b row hb => rowMatchesRaw_eq hW hP hb) hex
        have hrow'eq : row' = findRow xs v.1 v.2 := hfindEq (findRow xs v.1) (fun _ _ => rfl)
        subst hrow'eq
        obtain ⟨-, hrow2Dec⟩ := decode_pair_fields hfindDec
        have hdist := (hvnode.2.2.2.2 _ hrow'mem).2.2
        have hxkl : decodeNat bw < (findRow xs v.1 v.2).2.length := by
          rw [exk, hdist.1]; exact hxk_lt
        have hfracDec := frameAt_decode hrow2Dec hxkl
        obtain ⟨hf1, hf2⟩ := decode_pair_fields hfracDec
        have ef1 : decodeNat (firstFrame (frameAt bw (afterFrame
            (findRaw rowMatchesRaw (delimit W ++ firstFrame bn) (afterFrame bn))))) =
            ((findRow xs v.1 v.2).2.getD xk (0, 0)).1 := by
          have := Option.some.inj hf1
          rw [List.getD_eq_getElem _ _ (exk ▸ hxkl)]
          simpa [exk] using this
        have ef2 : decodeNat (afterFrame (frameAt bw (afterFrame
            (findRaw rowMatchesRaw (delimit W ++ firstFrame bn) (afterFrame bn))))) =
            ((findRow xs v.1 v.2).2.getD xk (0, 0)).2 := by
          have := Option.some.inj hf2
          rw [List.getD_eq_getElem _ _ (exk ▸ hxkl)]
          simpa [exk] using this
        have hqmem : (findRow xs v.1 v.2).2.getD xk (0, 0) ∈ (findRow xs v.1 v.2).2 := by
          rw [List.getD_eq_getElem _ _ (exk ▸ hxkl)]
          exact List.getElem_mem _
        obtain ⟨hq1sz, hq2sz⟩ := node_frac_size_le hbv hrow'mem hqmem
        let A' := A * ((findRow xs v.1 v.2).2.getD xk (0, 0)).1
        let B' := B * ((findRow xs v.1 v.2).2.getD xk (0, 0)).2
        have hsum' : (bns'.map List.length).sum ≤ M := by
          simp only [List.map_cons, List.sum_cons] at hsum; omega
        have hA' : A' ≤ 2 ^ (M - (bns'.map List.length).sum) := by
          have h1 : ((findRow xs v.1 v.2).2.getD xk (0, 0)).1 ≤ 2 ^ bn.length :=
            (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) hq1sz)
          have h2 := Nat.mul_le_mul hA h1
          rw [← pow_add] at h2
          have hexp : M - (bn.length + (bns'.map List.length).sum) + bn.length =
              M - (bns'.map List.length).sum := by
            simp only [List.map_cons, List.sum_cons] at hsum; omega
          simpa [A', List.map_cons, List.sum_cons, hexp] using h2
        have hB' : B' ≤ 2 ^ (M - (bns'.map List.length).sum) := by
          have h1 : ((findRow xs v.1 v.2).2.getD xk (0, 0)).2 ≤ 2 ^ bn.length :=
            (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) hq2sz)
          have h2 := Nat.mul_le_mul hB h1
          rw [← pow_add] at h2
          have hexp : M - (bn.length + (bns'.map List.length).sum) + bn.length =
              M - (bns'.map List.length).sum := by
            simp only [List.map_cons, List.sum_cons] at hsum; omega
          simpa [B', List.map_cons, List.sum_cons, hexp] using h2
        have szB : ∀ {X : ℕ}, X ≤ 2 ^ M → (encodeNat X).length ≤ target.length := fun hX => by
          rw [BinaryNatEncoding.length_encodeNat]
          exact (Nat.size_le.mpr (hX.trans_lt (Nat.pow_lt_pow_right (by decide)
            (Nat.lt_succ_self M)))).trans hM
        have hAsz := szB (hA.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
        have hBsz := szB (hB.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
        have hA'sz := szB (hA'.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
        have hB'sz := szB (hB'.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
        have hs : stepJoint (stJoint target (encodeNat A) (encodeNat B) W
            (delimit bn ++ (bns'.map delimit).flatten)
            (delimit bw ++ (bws'.map delimit).flatten)) =
            stJoint target (encodeNat A') (encodeNat B') W
              (bns'.map delimit).flatten (bws'.map delimit).flatten := by
          simp only [stepJoint, stJoint, firstFrame_padBox, afterFrame_afterFrame_padBox,
            firstFrame_delimit, afterFrame_delimit, hne1, hne2, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, natMul_eq, decode_encodeNat, ef1, ef2, A', B']
        have hlen' : (stepJoint (stJoint target (encodeNat A) (encodeNat B) W
            (delimit bn ++ (bns'.map delimit).flatten)
            (delimit bw ++ (bws'.map delimit).flatten))).length ≤
            (stJoint target (encodeNat A) (encodeNat B) W
              (delimit bn ++ (bns'.map delimit).flatten)
              (delimit bw ++ (bws'.map delimit).flatten)).length + 0 := by
          rw [hs]
          simp only [stJoint, length_padBox _ hAsz, length_padBox _ hBsz,
            length_padBox _ hA'sz, length_padBox _ hB'sz, List.length_append, length_delimit]
          omega
        simp only [List.map_cons, List.flatten_cons, jointProd]
        rw [guard_of hlen', hs]
        exact stepJoint_iterate target W d n xs hW hxlen hxB M hM k bns' bws' vs' xks' A' B'
          (by simp at hk; omega) hrestN hrestW (by simp at hlen; omega)
          (fun u hu => hvs u (by simp [hu])) (fun a ha => hxks a (by simp [ha])) hA' hB' hsum'

private def jointFin (W nodes : List Bool) : List Bool :=
  let target := nodes ++ [false]
  let init := stJoint target [true] [true] W nodes W
  (guard 0 stepJoint)^[(bitEncode init).length + 1] init

private def jointProdOkRaw (W nodes thr : List Bool) : Bool :=
  let fin := jointFin W nodes
  let A := firstFrame fin
  let B := firstFrame (afterFrame (afterFrame fin))
  let pPlus := firstFrame (firstFrame thr)
  let pMinus := afterFrame (firstFrame thr)
  let q := afterFrame thr
  decide (decodeNat (natMul pPlus B) < decodeNat (natAdd (natMul A q) (natMul pMinus B)))

private theorem sum_blocks_length_le : ∀ bs : List (List Bool),
    (bs.map List.length).sum ≤ (bs.map delimit).flatten.length
  | [] => by simp
  | b :: bs => by
    have := sum_blocks_length_le bs
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append, length_delimit]
    omega

private theorem jointProdOkRaw_eq {W nodesRaw thrRaw : List Bool}
    {xs : List ℕ} {nodes : List Node} {thr : (ℕ × ℕ) × ℕ} {d : ℕ}
    (hW : bitDecode W = some xs) (hN : bitDecode nodesRaw = some nodes)
    (hT : bitDecode thrRaw = some thr)
    (hnodes : ∀ k (hk : k < nodes.length), IsNode d k nodes[k])
    (hxlen : xs.length = nodes.length) (hxB : ∀ a ∈ xs, a < d) :
    jointProdOkRaw W nodesRaw thrRaw =
      let ab := jointProd xs nodes xs (1, 1)
      decide (thr.1.1 * ab.2 < ab.1 * thr.2 + thr.1.2 * ab.2) := by
  have hN' := hN
  have hW' := hW
  change (undelimitBlocks nodesRaw).bind (List.mapM bitDecode) = some nodes at hN'
  obtain ⟨bns, hbn, hmn⟩ := Option.bind_eq_some_iff.mp hN'
  have hfn := List.mapM_eq_some_iff_forall₂.mp hmn
  have exN := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbn
  change (undelimitBlocks W).bind (List.mapM bitDecode) = some xs at hW'
  obtain ⟨bws, hbw, hmw⟩ := Option.bind_eq_some_iff.mp hW'
  have hfw := List.mapM_eq_some_iff_forall₂.mp hmw
  have exW := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbw
  have hk : bns.length ≤
      (bitEncode (stJoint (nodesRaw ++ [false]) [true] [true] W nodesRaw W)).length + 1 := by
    have := Cslib.Complexity.PolynomialEncoding.blocks_length_le hbn
    rw [length_bitEncode_bits]
    simp only [stJoint, padBox, List.length_append, length_delimit]
    omega
  have hsum : (bns.map List.length).sum ≤ nodesRaw.length := by
    rw [exN]; exact sum_blocks_length_le bns
  have hvs : ∀ v ∈ nodes, ∃ j < nodes.length, IsNode d j v := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ⟨j, hj, hnodes j hj⟩
  have hrun := stepJoint_iterate (nodesRaw ++ [false]) W d nodes.length xs hW hxlen hxB
    nodesRaw.length (by simp)
    ((bitEncode (stJoint (nodesRaw ++ [false]) [true] [true] W nodesRaw W)).length + 1)
    bns bws nodes xs 1 1 hk hfn hfw hxlen.symm hvs hxB
    (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by decide)) hsum
  rw [← exN, ← exW] at hrun
  have hfin : jointFin W nodesRaw =
      stJoint (nodesRaw ++ [false]) (encodeNat (jointProd xs nodes xs (1, 1)).1)
        (encodeNat (jointProd xs nodes xs (1, 1)).2) W [] [] := hrun
  obtain ⟨hT1, hT2⟩ := decode_pair_fields hT
  obtain ⟨hTp, hTm⟩ := decode_pair_fields hT1
  have ep : decodeNat (firstFrame (firstFrame thrRaw)) = thr.1.1 := Option.some.inj hTp
  have em : decodeNat (afterFrame (firstFrame thrRaw)) = thr.1.2 := Option.some.inj hTm
  have eq : decodeNat (afterFrame thrRaw) = thr.2 := Option.some.inj hT2
  simp only [jointProdOkRaw, hfin, stJoint, firstFrame_padBox, afterFrame_afterFrame_padBox,
    natMul_eq, natAdd_eq, decode_encodeNat, ep, em, eq]

private theorem polyJointProdOkRaw {W nodes thr : List Bool → List Bool}
    (hW : IsPolyTime W) (hN : IsPolyTime nodes) (hT : IsPolyTime thr) :
    IsPolyTime fun s => jointProdOkRaw (W s) (nodes s) (thr s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hrm : IsPolyTime fun s => rowMatchesRaw (firstFrame s) (afterFrame s) :=
    polyAll2 (P := fun W j a => decide (decodeNat (frameAt j W) = decodeNat a))
      (polyNatEq (polyFrameAt (hA.comp hF) hF) (hA.comp hA))
      (hF.comp hF) (hF.comp hA) (hA.comp hF)
  have hA' := hF
  have hs1 := hA.comp hA
  have hB' := hs1.comp hF
  have hs2 := hs1.comp (hA.comp hA)
  have ht := hs2.comp hF
  have hs3 := hs2.comp hA
  have hW' := hs3.comp hF
  have hs4 := hs3.comp hA
  have hnRem := hs4.comp hF
  have hwRem := hs4.comp hA
  have hv := hnRem.comp hF
  have hxk := hwRem.comp hF
  have hrow := polyFindRaw hrm (polyPack hW' (hv.comp hF)) (hv.comp hA)
  have hfrac := polyFrameAt hxk (hrow.comp hA)
  have hAnew := polyNatMul hA' (hfrac.comp hF)
  have hBnew := polyNatMul hB' (hfrac.comp hA)
  have hstepRaw :=
    polyIte (combine Bool.or (hnRem.comp polyIsEmpty) (hwRem.comp polyIsEmpty)) polyId
      (polyPadBox ht hAnew (polyPadBox ht hBnew
        (polyPack ht (polyPack hW' (polyPack (hnRem.comp hA) (hwRem.comp hA))))))
  have hstep : IsPolyTime stepJoint :=
    polyOfEq hstepRaw fun s => by simp only [Function.comp_apply, stepJoint, stJoint]
  have htarget := polyAppend hN (polyConst [false])
  have hinit := polyPadBox htarget (polyConst [true])
    (polyPadBox htarget (polyConst [true]) (polyPack htarget (polyPack hW (polyPack hN hW))))
  have hfin : IsPolyTime fun s => jointFin (W s) (nodes s) :=
    polyOfEq (hinit.comp (polyIterGuard 0 hstep)) fun s => by
      simp only [Function.comp_apply, jointFin, stJoint]
  have hAfin := hfin.comp hF
  have hBfin := hfin.comp (hs1.comp hF)
  have hpPlus := (hT.comp hF).comp hF
  have hpMinus := (hT.comp hF).comp hA
  have hq := hT.comp hA
  have hraw := polyNatLt (polyNatMul hpPlus hBfin)
    (polyNatAdd (polyNatMul hAfin hq) (polyNatMul hpMinus hBfin))
  exact polyOfEq hraw fun s => by simp only [Function.comp_apply, jointProdOkRaw]

/-! ### The full raw verifier -/

private def checkRaw (x w : List Bool) : Bool :=
  let D := firstFrame x
  let x1 := afterFrame x
  let nodes := firstFrame x1
  let x2 := afterFrame x1
  let ev := firstFrame x2
  let thr := afterFrame x2
  !D.isEmpty &&
    nodesOkRaw D nodes &&
    nodupRaw (fun e₁ e₂ => decide (decodeNat (firstFrame e₁) = decodeNat (firstFrame e₂))) ev &&
    allF (fun c e => frameLt (firstFrame e) (afterFrame c) &&
      decide (decodeNat (afterFrame e) < decodeNat (firstFrame c))) (delimit D ++ nodes) ev &&
    !(afterFrame thr).isEmpty &&
    all2 (fun _ _ _ => true) [] w nodes &&
    allF (fun D a => decide (decodeNat a < decodeNat D)) D w &&
    allF (fun W e => decide (decodeNat (frameAt (firstFrame e) W) = decodeNat (afterFrame e)))
      w ev &&
    jointProdOkRaw w nodes thr

private theorem checkRaw_eq {x w : List Bool} {i : MostProbableExplanationInstance}
    {xs : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some xs) :
    checkRaw x w = check i xs := by
  obtain ⟨d, nodes, ev, thr⟩ := i
  obtain ⟨hD, hx1⟩ := decode_pair_fields hx
  obtain ⟨hN, hx2⟩ := decode_pair_fields hx1
  obtain ⟨hE, hT⟩ := decode_pair_fields hx2
  obtain ⟨-, hTq⟩ := decode_pair_fields hT
  have ed : decodeNat (firstFrame x) = d := Option.some.inj hD
  have eq : decodeNat (afterFrame (afterFrame (afterFrame (afterFrame x)))) = thr.2 :=
    Option.some.inj hTq
  have hd_pos : (!(firstFrame x).isEmpty) = decide (0 < d) := not_isEmpty_eq_decide_pos ed
  have hq_pos : (!(afterFrame (afterFrame (afterFrame (afterFrame x)))).isEmpty) =
      decide (0 < thr.2) := not_isEmpty_eq_decide_pos eq
  have hevN : nodupRaw (fun e₁ e₂ => decide (decodeNat (firstFrame e₁) = decodeNat (firstFrame e₂)))
      (firstFrame (afterFrame (afterFrame x))) =
      nodupBool (fun e₁ e₂ => decide (e₁.1 = e₂.1)) ev :=
    nodupRaw_decode hE fun b₁ b₂ e₁ e₂ h1 h2 => by
      obtain ⟨h11, -⟩ := decode_pair_fields h1
      obtain ⟨h21, -⟩ := decode_pair_fields h2
      rw [Option.some.inj h11, Option.some.inj h21]
  have hevB : allF (fun c e => frameLt (firstFrame e) (afterFrame c) &&
      decide (decodeNat (afterFrame e) < decodeNat (firstFrame c)))
      (delimit (firstFrame x) ++ firstFrame (afterFrame x))
      (firstFrame (afterFrame (afterFrame x))) =
      ev.all (fun e => decide (e.1 < nodes.length) && decide (e.2 < d)) := by
    refine allF_decode hE fun b e hb => ?_
    obtain ⟨hb1, hb2⟩ := decode_pair_fields hb
    simp only [firstFrame_delimit, afterFrame_delimit, frameLt_decode hN,
      Option.some.inj hb1, Option.some.inj hb2, ed]
  have hxlen : all2 (fun _ _ _ => true) [] w (firstFrame (afterFrame x)) =
      decide (xs.length = nodes.length) := by
    rw [all2_decode (P := fun _ _ _ => true) (Q := fun _ _ => true) hw hN
      (fun _ _ _ _ _ _ => rfl)]
    simp
  have hxB : allF (fun D a => decide (decodeNat a < decodeNat D)) (firstFrame x) w =
      xs.all (fun a => decide (a < d)) :=
    allF_decode hw fun _ _ h => by rw [Option.some.inj h, ed]
  have hag : allF (fun W e => decide (decodeNat (frameAt (firstFrame e) W) =
      decodeNat (afterFrame e))) w (firstFrame (afterFrame (afterFrame x))) =
      ev.all (fun e => decide (xs.getD e.1 0 = e.2)) := by
    refine allF_decode hE fun b e hb => ?_
    obtain ⟨hb1, hb2⟩ := decode_pair_fields hb
    rw [decodeNat_frameAt_eq_getD hw, Option.some.inj hb1, Option.some.inj hb2]
  simp only [checkRaw, check, hd_pos, nodesOkRaw_eq hN, ed, hevN, hevB, hq_pos, hxlen, hxB, hag]
  by_cases hpre : (decide (0 < d) && nodesOkBool d 0 nodes &&
      nodupBool (fun e₁ e₂ => decide (e₁.1 = e₂.1)) ev &&
      ev.all (fun e => decide (e.1 < nodes.length) && decide (e.2 < d)) &&
      decide (0 < thr.2) && decide (xs.length = nodes.length) &&
      xs.all (fun a => decide (a < d))) = true
  · rw [hpre, Bool.true_and]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hpre
    obtain ⟨⟨⟨⟨⟨⟨hd, hns⟩, -⟩, -⟩, -⟩, hxl⟩, hxb⟩ := hpre
    have hns' : ∀ k (hk : k < nodes.length), IsNode d k nodes[k] := by
      simpa using (nodesOkBool_eq_true d hd 0 nodes).mp hns
    rw [jointProdOkRaw_eq hw hN hT hns' hxl hxb]
  · have hpref := Bool.eq_false_iff.mpr hpre
    simp [hpref]

def Verification.verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MostProbableExplanationInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

theorem Verification.verify_of_decode {x w : List Bool} {i : MostProbableExplanationInstance}
    {xs : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some xs) :
    Verification.verify (x, w) = check i xs := by
  simp [Verification.verify, hx, hw, checkRaw_eq hx hw]

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hD := hX.comp hF
  have hx1 := hX.comp hA
  have hN := hx1.comp hF
  have hx2 := hx1.comp hA
  have hE := hx2.comp hF
  have hT := hx2.comp hA
  have h1 := polyNotB (hD.comp polyIsEmpty)
  have h2 := polyNodesOkRaw hD hN
  have h3 := polyNodupRaw
    (eq := fun e₁ e₂ => decide (decodeNat (firstFrame e₁) = decodeNat (firstFrame e₂)))
    (polyOfEq (polyNatEq (hF.comp hF) (hA.comp hF)) fun _ => rfl) hE
  have h4 := polyAllF
    (P := fun c e => frameLt (firstFrame e) (afterFrame c) &&
      decide (decodeNat (afterFrame e) < decodeNat (firstFrame c)))
    (polyOfEq (combine Bool.and (polyFrameLt (hA.comp hF) (hF.comp hA))
      (polyNatLt (hA.comp hA) (hF.comp hF))) fun _ => rfl)
    (polyPack hD hN) hE
  have h5 := polyNotB ((hT.comp hA).comp polyIsEmpty)
  have h6 := polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true])) (polyConst []) hW hN
  have h7 := polyAllF (P := fun D a => decide (decodeNat a < decodeNat D)) (polyNatLt hA hF) hD hW
  have h8 := polyAllF (P := fun W e =>
      decide (decodeNat (frameAt (firstFrame e) W) = decodeNat (afterFrame e)))
    (polyNatEq (polyFrameAt (hA.comp hF) hF) (hA.comp hA)) hW hE
  have h9 := polyJointProdOkRaw hW hN hT
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and h1 h2) h3) h4) h5)
    h6) h7) h8) h9

theorem Verification.polyVerify : IsPolyTime Verification.verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hnat := polyDecodable_nat
  have hpair := polyDecodable_prod hnat hnat
  have hnode : PolyDecodable Node :=
    polyDecodable_prod (polyDecodable_list hnat)
      (polyDecodable_list (polyDecodable_prod (polyDecodable_list hnat) (polyDecodable_list hpair)))
  have hinst : PolyDecodable MostProbableExplanationInstance :=
    polyDecodable_prod hnat (polyDecodable_prod (polyDecodable_list hnode)
      (polyDecodable_prod (polyDecodable_list hpair) (polyDecodable_prod hpair hnat)))
  have hcert : PolyDecodable Certificate := polyDecodable_list hnat
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, Verification.verify]

/-! ### The certificate is short -/

private theorem length_cert_le_of_decode {x : List Bool} {i : MostProbableExplanationInstance}
    {xs : Certificate} (hx : bitDecode x = some i) (hlen : xs.length = i.2.1.length)
    (hB : ∀ a ∈ xs, a < i.1) :
    (bitEncode xs).length ≤ 3 * (x.length + 1) ^ 2 := by
  obtain ⟨d, nodes, ev, thr⟩ := i
  obtain ⟨Dp, r1, rfl, hDp, hr1⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Np, r2, rfl, hNp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr1
  have ed : decodeNat Dp = d := Option.some.inj hDp
  have hsd : d.size ≤ Dp.length + 1 := ed ▸ size_decodeNat_le Dp
  have hn : nodes.length ≤ Np.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hNp
  have hxs := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le xs d.size
    (fun a ha => Nat.size_le_size (hB a ha).le)
  rw [hlen] at hxs
  have h1 : nodes.length * (2 * d.size + 1) ≤ Np.length * (2 * (Dp.length + 1) + 1) :=
    Nat.mul_le_mul hn (by omega)
  simp only [List.length_append, length_delimit]
  set X := 2 * Dp.length + 1 + (2 * Np.length + 1 + r2.length)
  have h2 : Np.length * (2 * (Dp.length + 1) + 1) ≤ X * (3 * (X + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- **MOST PROBABLE EXPLANATION (D-MPE) in Bayesian networks belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem mostProbableExplanation_mem_NP :
    mostProbableExplanationDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 3 * (Polynomial.X + 1) ^ 2, Verification.verify, Verification.polyVerify,
    fun x => ?_⟩
  cases hx : bitDecode (α := MostProbableExplanationInstance) x with
  | none =>
    simp [mostProbableExplanationDec, hx, Verification.verify]
  | some i =>
    simp only [mostProbableExplanationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨xs, hlen, hB, hchk⟩ := check_complete hw hf
      refine ⟨bitEncode xs, ?_, ?_⟩
      · simpa using length_cert_le_of_decode hx hlen hB
      · rw [Verification.verify_of_decode hx (bitDecode_bitEncode _)]
        exact hchk
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [Verification.verify, hw] at hv
      | some xs =>
        rw [Verification.verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MostProbableExplanation
