/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MostProbableExplanationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Computability.TuringMachine.Composition

/-!
# MOST PROBABLE EXPLANATION (D-MPE) in Bayesian networks belongs to NP

A certificate for an instance `i = (d, nodes, ev, ((p⁺, p⁻), q))` is a list `xs : List ℕ` of
length `nodes.length`, listing the assigned value `xs[k] < d` for each variable `k`. For a
well-formed feasible `i` whose canonical bitstring encoding has length `n`, some certificate that
passes the check has a canonical encoding of length at most `n (2 n + 1)`.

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

The verifier is this check on decoded values. It is shown to be raw polynomial-time
(`Cslib.Complexity.PolynomialEncoding.PolyRaw`) by rewriting its recursions as list operations: a
closed form of `isDistBool` with one common denominator, a table lookup by filtering, the joint
numerator and denominator as products of lists, and the capped power as a left fold. Membership in
NP then follows from `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.

## Main results

* `MetaMathlibExt.Complexity.NPComplete.MostProbableExplanation.mostProbableExplanation_mem_NP`:
  MOST PROBABLE EXPLANATION (D-MPE) in Bayesian networks belongs to NP.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.MostProbableExplanation

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.MachineLearning.GraphicalModels
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
  (PolyDecodable polyDecodable_list polyDecodable_nat polyDecodable_prod)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyDelimit)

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

/-! ### The check as a list program -/

/-- For fractions with positive denominators, the sum is `1` exactly when the numerators over the
product of all denominators add up to that product. -/
private theorem sum_div_eq_one_iff {θ : List (ℕ × ℕ)} (h : ∀ q ∈ θ, 0 < q.2) :
    (θ.map fun q => (q.1 : ℚ) / q.2).sum = 1 ↔
      (θ.map fun q => q.1 * ((θ.map Prod.snd).prod / q.2)).sum = (θ.map Prod.snd).prod := by
  set P := (θ.map Prod.snd).prod with hP
  have hP0 : (P : ℚ) ≠ 0 := by
    refine Nat.cast_ne_zero.mpr (List.prod_ne_zero fun h0 => ?_)
    obtain ⟨q, hq, hq0⟩ := List.mem_map.mp h0
    exact (h q hq).ne' hq0
  have hsum : ((θ.map fun q => q.1 * (P / q.2)).sum : ℚ) =
      (θ.map fun q => (q.1 : ℚ) / q.2).sum * P := by
    rw [Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
    have hdvd : q.2 ∣ P := List.dvd_prod (List.mem_map_of_mem hq)
    simp only [Function.comp_apply, Nat.cast_mul,
      Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (h q hq).ne')]
    ring
  rw [← Nat.cast_inj (R := ℚ), hsum, mul_eq_right₀ hP0]

private theorem isDistBool_eq (d : ℕ) (θ : List (ℕ × ℕ)) :
    isDistBool d θ = (decide (θ.length = d) &&
      θ.all (fun q => decide (0 < q.2) && decide (q.1 ≤ q.2)) &&
      decide ((θ.map fun q => q.1 * ((θ.map Prod.snd).prod / q.2)).sum =
        (θ.map Prod.snd).prod)) := by
  rw [Bool.eq_iff_iff, isDistBool_eq_true]
  simp only [IsDistribution, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
  exact and_congr_right fun _ => and_congr_right fun h =>
    sum_div_eq_one_iff fun q hq => (h q hq).1

private theorem nodupBool_eq {α β : Type} [DecidableEq β] (f : α → β) (l : List α) :
    nodupBool (fun a b => decide (f a = f b)) l = decide ((l.map f).dedup = l.map f) := by
  rw [Bool.eq_iff_iff, nodupBool_eq_true f _ fun _ _ => rfl, decide_eq_true_eq,
    List.dedup_eq_self]

private theorem powCap_eq_foldl (d L : ℕ) : ∀ (ps : List ℕ) (acc : ℕ),
    powCap d L ps acc = ps.foldl (fun s _ => if s * d ≤ L then s * d else 0) acc
  | [], _ => rfl
  | _ :: ps, _ => powCap_eq_foldl d L ps _

private theorem nodesOkBool_eq (d : ℕ) : ∀ (k : ℕ) (vs : List Node),
    nodesOkBool d k vs = (vs.zipIdx k).all fun p => isNodeBool d p.2 p.1
  | _, [] => rfl
  | k, v :: vs => by simp [nodesOkBool, nodesOkBool_eq d (k + 1) vs]

private theorem findRow_eq (xs parents : List ℕ) : ∀ rs : List (List ℕ × List (ℕ × ℕ)),
    findRow xs parents rs =
      (rs.filter fun r => decide (r.1 = parents.map fun j => xs.getD j 0)).headD ([], [])
  | [] => rfl
  | r :: rs => by
    have hr := rowMatches_eq_true_iff xs parents r
    by_cases h : r.1 = parents.map fun j => xs.getD j 0 <;>
      simp only [findRow, hr, h, List.filter_cons, decide_true, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.headD_cons, findRow_eq xs parents rs]

private theorem jointProd_eq (xs : List ℕ) : ∀ (vs : List Node) (xks : List ℕ) (p : ℕ × ℕ),
    jointProd xs vs xks p =
      (p.1 * ((vs.zip xks).map fun z => ((findRow xs z.1.1 z.1.2).2.getD z.2 (0, 0)).1).prod,
        p.2 * ((vs.zip xks).map fun z => ((findRow xs z.1.1 z.1.2).2.getD z.2 (0, 0)).2).prod)
  | [], _, _ => by simp [jointProd]
  | _ :: _, [], _ => by simp [jointProd]
  | _ :: vs, _ :: xks, _ => by simp [jointProd, jointProd_eq xs vs xks, Nat.mul_assoc]

/-! ### The check is polynomial-time -/

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.listProd

@[local fun_prop]
private theorem polyRaw_zip {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {l : α → List β} {m : α → List γ} (hl : PolyRaw l) (hm : PolyRaw m) :
    PolyRaw fun a => (l a).zip (m a) :=
  (hl.pair hm).comp PolyRaw.zip

/-- If `d`, `L` and `ps` are raw polynomial-time, then so is `a ↦ powCap (d a) (L a) (ps a) 1`:
every partial product, starting from `1`, is at most `max 1 (L a)`. -/
@[local fun_prop]
private theorem polyRaw_powCap {α : Type} [BitstringEncoding α] {d L : α → ℕ} {ps : α → List ℕ}
    (hd : PolyRaw d) (hL : PolyRaw L) (hps : PolyRaw ps) :
    PolyRaw fun a => powCap (d a) (L a) (ps a) 1 := by
  obtain ⟨q, hq⟩ := hL.length_bound
  have hle (d L : ℕ) : ∀ (ps : List ℕ) (s : ℕ), s ≤ max 1 L →
      ps.foldl (fun s _ => if s * d ≤ L then s * d else 0) s ≤ max 1 L := by
    intro ps
    induction ps with
    | nil => exact fun _ hs => hs
    | cons _ ps ih => exact fun s _ => ih _ (by dsimp only; split <;> omega)
  refine (PolyRaw.foldl_ctx (c := fun _ => 1)
    (f := fun p : α × ℕ × ℕ => if p.2.1 * d p.1 ≤ L p.1 then p.2.1 * d p.1 else 0)
    (PolyRaw.const 1) hps ?_ (q + 1) fun a j => ?_).congr
      fun a => (powCap_eq_foldl (d a) (L a) (ps a) 1).symm
  · have hd' : PolyRaw fun p : α × ℕ × ℕ => d p.1 := PolyRaw.fst.comp hd
    have hL' : PolyRaw fun p : α × ℕ × ℕ => L p.1 := PolyRaw.fst.comp hL
    fun_prop
  · have h1 := PolyRaw.length_encode_nat_mono (hle (d a) (L a) ((ps a).take j) 1 (le_max_left _ _))
    have h2 := hq a
    have h3 : (bitEncode (max 1 (L a))).length ≤ (bitEncode (L a)).length + 1 := by
      rcases max_choice 1 (L a) with h | h <;> rw [h]
      exacts [Nat.le_add_left 1 _, Nat.le_succ _]
    simp only [Polynomial.eval_add, Polynomial.eval_one]
    omega

private theorem polyRaw_check :
    PolyRaw fun z : MostProbableExplanationInstance × Certificate => check z.1 z.2 := by
  have hid (l : List ℕ) : nodupBool (fun a b => decide (a = b)) l = decide (l.dedup = l) := by
    simpa using nodupBool_eq id l
  simp only [check, nodesOkBool_eq, isNodeBool, hid, nodupBool_eq Prod.fst, isDistBool_eq,
    jointProd_eq, findRow_eq]
  fun_prop

/-! ### The verifier on bit strings -/

private theorem polyCanonical_instance : PolyCanonical MostProbableExplanationInstance :=
  have hn := polyCanonical_nat
  have hp := polyCanonical_prod hn hn
  have hl := polyCanonical_list hn
  polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hl
    (polyCanonical_list (polyCanonical_prod hl (polyCanonical_list hp)))))
      (polyCanonical_prod (polyCanonical_list hp) (polyCanonical_prod hp hn)))

private theorem polyDecodable_instance : PolyDecodable MostProbableExplanationInstance :=
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have hl := polyDecodable_list hn
  polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hl
    (polyDecodable_list (polyDecodable_prod hl (polyDecodable_list hp)))))
      (polyDecodable_prod (polyDecodable_list hp) (polyDecodable_prod hp hn)))

/-- If `x` decodes as `a` and `w` as `b`, then `delimit x ++ w` decodes as `(a, b)`. -/
private theorem decode_delimit_append {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x w : List Bool} {a : α} {b : β} (hx : bitDecode x = some a) (hw : bitDecode w = some b) :
    bitDecode (delimit x ++ w) = some (a, b) := by
  change (match undelimit (delimit x ++ w) with
    | none => none
    | some (block, rest) => match bitDecode (α := α) block, bitDecode (α := β) rest with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  simp [hx, hw]

/-- The verifier on bit strings: it reads `q.1` as an encoded instance and `q.2` as an encoded
certificate, rejects when either fails to decode, and otherwise accepts exactly when `check` holds
on the decoded pair. -/
def Verification.verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MostProbableExplanationInstance × Certificate) (delimit q.1 ++ q.2)).elim false
    fun z => check z.1 z.2

theorem Verification.verify_of_decode {x w : List Bool} {i : MostProbableExplanationInstance}
    {xs : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some xs) :
    Verification.verify (x, w) = check i xs := by
  simp [Verification.verify, decode_delimit_append hx hw]

theorem Verification.polyVerify : IsPolyTime Verification.verify :=
  IsPolyTime.comp (PolyRaw.isPolyTime
      ((PolyRaw.fst.comp (.of_bits polyDelimit)).append PolyRaw.snd))
    (polyRaw_check.decodeElim (polyCanonical_prod polyCanonical_instance
        (polyCanonical_list polyCanonical_nat))
      (polyDecodable_prod polyDecodable_instance (polyDecodable_list polyDecodable_nat)) false)

/-! ### Membership in NP -/

/-- A list with one entry for each node of `i`, all below `i.1`, has an encoding of length at most
`n (2 n + 1)`, where `n` is the length of the encoding of `i`. -/
private theorem length_encode_cert_le {i : MostProbableExplanationInstance} {xs : Certificate}
    (hlen : xs.length = i.2.1.length) (hB : ∀ a ∈ xs, a < i.1) :
    (bitEncode xs).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  refine (PolyRaw.length_encode_list_le xs (bitEncode i).length fun a ha =>
    (PolyRaw.length_encode_nat_mono (hB a ha).le).trans (PolyRaw.length_encode_fst_le i)).trans
      (Nat.mul_le_mul_right _ ?_)
  rw [hlen]
  exact (PolyRaw.length_le_encode_list _).trans
    ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))

/-- **MOST PROBABLE EXPLANATION (D-MPE) in Bayesian networks belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem mostProbableExplanation_mem_NP :
    mostProbableExplanationDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw polyCanonical_instance polyDecodable_instance
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (P := fun i => WellFormed i ∧ MostProbableExplanationFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ => check_sound) (Polynomial.X * (2 * Polynomial.X + 1)) fun i ⟨hw, hf⟩ => ?_
  · cases hx : bitDecode (α := MostProbableExplanationInstance) x <;>
      simp [mostProbableExplanationDec, hx]
  · obtain ⟨xs, hlen, hB, hchk⟩ := check_complete hw hf
    exact ⟨xs, hchk, by simpa using length_encode_cert_le hlen hB⟩

end MetaMathlibExt.Complexity.NPComplete.MostProbableExplanation
