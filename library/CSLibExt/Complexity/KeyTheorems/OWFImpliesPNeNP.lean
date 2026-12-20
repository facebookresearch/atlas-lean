/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Classes
public import MathlibExt.Computability.BinaryNatEncoding
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Computability.Complexity.SearchProblems

/-!
# One-way functions imply P ≠ NP

If a one-way function family `f` exists, then `P ≠ NP`. Suppose `P = NP`. Finding an `n`-bit
preimage of a given output under `f_n` is then a search problem in `FNP`: the instance carries
`n`, the output and `n` padding bits, a solution is an `n`-bit string, and the uniform evaluator
of `f` checks it in polynomial time. Since `P = NP` gives `FP = FNP`
(`Cslib.SearchProblemsWanted.fp_eq_fnp_iff_p_eq_np`), this search problem has a polynomial-time
solver. The solver, run on the instance built from the security parameter `n`, the output
`f_n(x)` and `n` coins used as padding, is a polynomial-time inverter that finds a preimage of
every output. Its success probability is `1` at every length, which is not negligible.

The polynomial-time solver comes from the self-reduction behind `FP = FNP`, which extends a
partial preimage one bit at a time while some extension of it is still a preimage, an `NP`
question decided in polynomial time when `P = NP`.

Source: O. Goldreich, Foundations of Cryptography, Vol. 1, Cambridge University Press, 2001,
Section 2.2 (not read; unverified), and [R. Impagliazzo, *A personal view of average-case
complexity*][impagliazzo1995averagecase] (not read; unverified), as the theorem cites them; the
proof is derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.OWFImpliesPNeNP

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

section proof

open MetaMathlibExt BitstringEncoding Cslib.Complexity Cslib.SearchProblemsWanted
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.ZipXor
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse

/-! ### Polynomial-time maps on bit strings and their pairs -/

private theorem polyPairOf {f g : List Bool → List Bool} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime (fun x => (f x, g x)) :=
  ((isPolyTime_dup.comp hg.map_fst).comp isPolyTime_swap).comp hf.map_fst

-- The two components of a pair, read off its encoding.
private def unpack (s : List Bool) : List Bool × List Bool :=
  (unframeBits (field true false s), unframeBits (field false true s))

private theorem polyUnpack : IsPolyTime unpack :=
  polyPairOf ((polyField _ _).comp (polyBlocks _ _ _)) ((polyField _ _).comp (polyBlocks _ _ _))

private theorem unpack_encode (q : List Bool × List Bool) : unpack (bitEncode q) = q := by
  rcases q with ⟨x, y⟩
  change (unframeBits (field _ _ (delimit (bitEncode x) ++ bitEncode y)),
    unframeBits (field _ _ (delimit (bitEncode x) ++ bitEncode y))) = _
  simp [field_delimit, unframeBits_encode]

-- Two polynomial-time maps on pairs make a polynomial-time map into pairs.
private theorem polyPair₂ {F G : List Bool × List Bool → List Bool} (hF : IsPolyTime F)
    (hG : IsPolyTime G) : IsPolyTime (fun q => (F q, G q)) :=
  polyFromRaw (polyPairOf (polyUnpack.comp hF) (polyUnpack.comp hG))
    (fun q => by simp [unpack_encode])

private theorem polyMapSnd {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun q : List Bool × List Bool => (q.1, f q.2)) :=
  (isPolyTime_swap.comp hf.map_fst).comp isPolyTime_swap

private theorem polyConcat : IsPolyTime (fun q : List Bool × List Bool => q.1 ++ q.2) := by
  apply polyEncoded (polyField true true)
  rintro ⟨x, y⟩
  change field _ _ (delimit (bitEncode x) ++ bitEncode y) = bitEncode (x ++ y)
  simp [field_delimit, DenseSAT.Converter.bitEncode_list, DenseSAT.Converter.encSnd]

private theorem length_bitEncode (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  rw [DenseSAT.Converter.bitEncode_list]
  induction l with
  | nil => rfl
  | cons b l ih =>
      simp only [DenseSAT.Converter.encSnd, List.flatMap_cons, List.length_append,
        List.length_cons, List.length_nil] at ih ⊢
      omega

/-! ### Equality of bit strings -/

private theorem scan_allFalse (s : List Bool) (q : Bool) :
    scan (fun (q : Bool) (b : Bool) => (q && !b, ([] : List Bool))) (fun q => [q]) q s =
      [q && s.all (fun b => !b)] := by
  induction s generalizing q with
  | nil => simp [scan]
  | cons b s ih => simp [scan, ih, Bool.and_assoc]

private theorem polyAllFalse : IsPolyTime (fun s : List Bool => s.all (fun b => !b)) := by
  apply polyDecode
  have h : scan (fun (q : Bool) (b : Bool) => (q && !b, ([] : List Bool))) (fun q => [q]) true =
      fun s => bitEncode (s.all (fun b => !b)) := by
    funext s
    rw [scan_allFalse, Bool.true_and]
    rfl
  exact h ▸ polyScan _ _ _

private theorem eq_of_all_zipWith_xor {a b : List Bool} (hl : a.length = b.length)
    (h : (List.zipWith xor a b).all (fun c => !c) = true) : a = b := by
  induction a generalizing b with
  | nil => exact (List.length_eq_zero_iff.1 hl.symm).symm
  | cons x a ih =>
      cases b with
      | nil => simp at hl
      | cons y b =>
          simp only [List.zipWith_cons_cons, List.all_cons, Bool.and_eq_true] at h
          have hxy : x = y := by cases x <;> cases y <;> simp_all
          rw [hxy, ih (by simpa using hl) h.2]

-- Equality of two bit strings is decidable in polynomial time.
theorem polyListEq : IsPolyTime (fun q : List Bool × List Bool => decide (q.1 = q.2)) := by
  have h₁ : IsPolyTime (fun q : List Bool × List Bool => decide (q.2.length ≤ q.1.length)) :=
    polyLengthLe
  have h₂ : IsPolyTime (fun q : List Bool × List Bool => decide (q.1.length ≤ q.2.length)) :=
    isPolyTime_swap.comp polyLengthLe
  have h₃ : IsPolyTime
      (fun q : List Bool × List Bool => (List.zipWith xor q.1 q.2).all (fun c => !c)) :=
    isPolyTime_zipWith_xor.comp polyAllFalse
  have h := polyCombinePair (polyCombinePair h₁ h₂) h₃
  convert h using 1
  funext q
  rcases q with ⟨a, b⟩
  by_cases hab : a = b
  · subst hab
    simp
  · simp only [hab, decide_false]
    symm
    by_cases hl : a.length = b.length
    · have hz : (List.zipWith xor a b).all (fun c => !c) = false := by
        by_contra hz
        exact hab (eq_of_all_zipWith_xor hl (by simpa using hz))
      simp [hz]
    · have : ¬ (b.length ≤ a.length ∧ a.length ≤ b.length) := fun h => hl (by omega)
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h₁ : b.length ≤ a.length
      · exact Or.inl (Or.inr (by omega))
      · exact Or.inl (Or.inl h₁)

/-! ### The search problem of preimages -/

-- The parts of an instance `bitEncode (n, (y, r))`: the binary payload of `n`, the output `y`
-- and the padding `r`.
private def natPart (z : List Bool) : List Bool := field true false z

private def targetPart (z : List Bool) : List Bool :=
  unframeBits (field true false (field false true z))

private def padPart (z : List Bool) : List Bool :=
  unframeBits (field false true (field false true z))

private theorem parts_encode (n : ℕ) (y r : List Bool) :
    natPart (bitEncode (n, (y, r))) = bitEncode n ∧ targetPart (bitEncode (n, (y, r))) = y ∧
      padPart (bitEncode (n, (y, r))) = r := by
  have h : bitEncode (n, (y, r)) =
      delimit (bitEncode n) ++ (delimit (bitEncode y) ++ bitEncode r) := rfl
  simp [natPart, targetPart, padPart, h, field_delimit, unframeBits_encode]

private theorem polyNatPart : IsPolyTime natPart := polyField _ _

private theorem polyTargetPart : IsPolyTime targetPart :=
  ((polyField false true).comp (polyField true false)).comp (polyBlocks _ _ _)

private theorem polyPadPart : IsPolyTime padPart :=
  ((polyField false true).comp (polyField false true)).comp (polyBlocks _ _ _)

-- The search problem of `n`-bit preimages under the evaluator `evalf`: on an instance
-- `bitEncode (n, (y, r))`, a solution is a string `w` with as many bits as `r` that `evalf`,
-- given `n` and `w`, sends to `y`.
private def preimageRel (evalf : List Bool → List Bool) : SearchRel := fun z w =>
  ((decide (w.length ≤ z.length) && decide (w.length ≤ (padPart z).length)) &&
    decide ((padPart z).length ≤ w.length)) &&
      decide (evalf (delimit (natPart z) ++ bitEncode w) = targetPart z)

private theorem preimageRel_mem_FNP {evalf : List Bool → List Bool} (hevalf : IsPolyTime evalf) :
    preimageRel evalf ∈ FNP := by
  refine ⟨⟨Polynomial.X, fun z w h => ?_⟩, ?_⟩
  · simp only [preimageRel, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa using h.1.1.1
  · have hA : IsPolyTime (fun q : List Bool × List Bool => decide (q.2.length ≤ q.1.length)) :=
      polyLengthLe
    have hB₁ : IsPolyTime
        (fun q : List Bool × List Bool => decide (q.2.length ≤ (padPart q.1).length)) :=
      polyPadPart.map_fst.comp polyLengthLe
    have hB₂ : IsPolyTime
        (fun q : List Bool × List Bool => decide ((padPart q.1).length ≤ q.2.length)) :=
      (polyPadPart.map_fst.comp isPolyTime_swap).comp polyLengthLe
    have hF : IsPolyTime
        (fun q : List Bool × List Bool => evalf (delimit (natPart q.1) ++ bitEncode q.2)) :=
      (((polyNatPart.comp polyDelimit).map_fst.comp (polyMapSnd polyEncode)).comp
        polyConcat).comp hevalf
    have hG : IsPolyTime (fun q : List Bool × List Bool => targetPart q.1) :=
      isPolyTime_fst.comp polyTargetPart
    have hC : IsPolyTime (fun q : List Bool × List Bool =>
        decide (evalf (delimit (natPart q.1) ++ bitEncode q.2) = targetPart q.1)) :=
      (polyPair₂ hF hG).comp polyListEq
    exact polyCombinePair (polyCombinePair (polyCombinePair hA hB₁) hB₂) hC

/-! ### The inverter -/

private def tailStep : Bool → Bool → Bool × List Bool
  | false, _ => (true, [])
  | true, b => (true, [b])

private theorem scan_tailStep_true (s : List Bool) : scan tailStep (fun _ => []) true s = s := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [scan, tailStep, ih]

private theorem polyTail : IsPolyTime (List.tail : List Bool → List Bool) := by
  have h : scan tailStep (fun _ => []) false = List.tail := by
    funext s
    cases s with
    | nil => rfl
    | cons b s => simp [scan, tailStep, scan_tailStep_true]
  exact h ▸ polyScan _ _ _

private theorem polyGetD : IsPolyTime (fun o : Option (List Bool) => o.getD []) := by
  apply polyEncoded polyTail
  rintro (_ | a) <;> rfl

-- The inverter: the solver of the preimage search problem, on the instance built from the
-- inverter's input.
private def inverter (solve : List Bool → Option (List Bool)) :
    ℕ × List Bool × List Bool → List Bool :=
  fun t => (solve (bitEncode t)).getD []

private theorem polyInverter {solve : List Bool → Option (List Bool)} (hsolve : IsPolyTime solve) :
    IsPolyTime (inverter solve) :=
  (polyEncode.comp hsolve).comp polyGetD

private theorem ofFn_getD {w : List Bool} {n : ℕ} (hw : w.length = n) :
    List.ofFn (fun i : Fin n => w.getD i.val false) = w := by
  subst hw
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp

private theorem inverter_spec {f : (n : ℕ) → (Fin n → Bool) → List Bool}
    {evalf : List Bool → List Bool}
    (hev : ∀ n, ∀ x : Fin n → Bool, evalf (bitEncode (n, List.ofFn x)) = f n x)
    {solve : List Bool → Option (List Bool)}
    (hspec : ∀ z : List Bool, match solve z with
      | some w => preimageRel evalf z w = true
      | none => ∀ w : List Bool, preimageRel evalf z w = false)
    (n : ℕ) (x r : Fin n → Bool) :
    f n (fun i => (inverter solve (n, f n x, List.ofFn r)).getD i.val false) = f n x := by
  set z := bitEncode (n, (f n x, List.ofFn r)) with hz
  obtain ⟨hn, hy, hr⟩ := parts_encode n (f n x) (List.ofFn r)
  rw [← hz] at hn hy hr
  have hlen : n ≤ z.length := by
    have h : z = delimit (bitEncode n) ++
        (delimit (bitEncode (f n x)) ++ bitEncode (List.ofFn r)) := rfl
    rw [h, List.length_append, List.length_append, length_bitEncode, List.length_ofFn]
    omega
  have hsol : preimageRel evalf z (List.ofFn x) = true := by
    simp only [preimageRel, hn, hy, hr, List.length_ofFn, hlen, le_refl, decide_true,
      Bool.and_self, Bool.true_and, decide_eq_true_eq]
    exact hev n x
  have hinv : inverter solve (n, f n x, List.ofFn r) = (solve z).getD [] := rfl
  have hs := hspec z
  cases hsz : solve z with
  | none =>
      rw [hsz] at hs
      rw [hs (List.ofFn x)] at hsol
      exact absurd hsol (by simp)
  | some w =>
      rw [hsz] at hs
      rw [hinv, hsz, Option.getD_some]
      simp only [preimageRel, hn, hy, hr, List.length_ofFn, Bool.and_eq_true,
        decide_eq_true_eq] at hs
      obtain ⟨⟨⟨-, hw₁⟩, hw₂⟩, hw⟩ := hs
      have hwn : w.length = n := le_antisymm hw₁ hw₂
      rw [← hev, ofFn_getD hwn]
      exact hw

private theorem invertSucc_inverter {f : (n : ℕ) → (Fin n → Bool) → List Bool}
    {evalf : List Bool → List Bool}
    (hev : ∀ n, ∀ x : Fin n → Bool, evalf (bitEncode (n, List.ofFn x)) = f n x)
    {solve : List Bool → Option (List Bool)}
    (hspec : ∀ z : List Bool, match solve z with
      | some w => preimageRel evalf z w = true
      | none => ∀ w : List Bool, preimageRel evalf z w = false)
    (n : ℕ) : invertSucc f (inverter solve) n n = 1 := by
  unfold invertSucc
  have hset : {p : (Fin n → Bool) × (Fin n → Bool) |
      f n (fun i => (inverter solve (n, f n p.1, List.ofFn p.2)).getD i.val false) = f n p.1} =
      Set.univ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact inverter_spec hev hspec n p.1 p.2
  rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card]
  simp [Fintype.card_prod, Fintype.card_bool, pow_add]

end proof

/-- **One-way functions imply P ≠ NP.** If some family $f$, assigning to each natural number $n$
and each $n$-bit string $x$ a bitstring $f_n(x)$, is a one-way function family, then
$\mathrm{P} \neq \mathrm{NP}$.

Source: O. Goldreich, Foundations of
Cryptography, Vol. 1, Cambridge University Press, 2001, Section 2.2 (one-way
functions imply P ≠ NP) (not read; unverified); [R. Impagliazzo, *A personal view of
average-case complexity*, Proceedings of Structure in Complexity Theory. Tenth Annual IEEE
Conference (1995), pp. 134-147 (five worlds)][impagliazzo1995averagecase] (not read; unverified). -/
theorem owf_implies_p_ne_np :
    ∀ f : (n : ℕ) → (Fin n → Bool) → List Bool, IsOneWayFunction f → P ≠ NP := by
  intro f hf hPNP
  obtain ⟨-, ⟨evalf, hevalf, hev⟩, hhard⟩ := hf
  have hFP : Cslib.SearchProblemsWanted.FP = Cslib.SearchProblemsWanted.FNP :=
    Cslib.SearchProblemsWanted.fp_eq_fnp_iff_p_eq_np.2 hPNP
  obtain ⟨-, solve, hsolve, hspec⟩ : preimageRel evalf ∈ Cslib.SearchProblemsWanted.FP :=
    hFP ▸ preimageRel_mem_FNP hevalf
  obtain ⟨N, hN⟩ := hhard Polynomial.X (inverter solve) (polyInverter hsolve) 1
  have h := hN (N + 2) (by omega)
  simp only [Polynomial.eval_X, invertSucc_inverter hev hspec, pow_one] at h
  rw [le_div_iff₀ (by positivity)] at h
  push_cast at h
  linarith

end MetaMathlibExt.Complexity.KeyTheorems.OWFImpliesPNeNP
