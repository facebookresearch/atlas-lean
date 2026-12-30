/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Complexity.KeyTheorems.MaxFlowInP.Internal.StepBits
import CSLibExt.Computability.Complexity.BoolClosure

public section

namespace MetaMathlibExt.Complexity.KeyTheorems.MaxFlowInP

open Cslib.Complexity.Classes
open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.MaxFlowInP.Internal

/-!
# Max flow is in P (Edmonds-Karp)

The max-flow decision problem (`maxFlowDec`) belongs to the complexity class `P` (`max_flow_in_p`).
An encoded instance `(n, E, s, t, K)` specifies a vertex count `n`, a list `E` of directed arcs
`(u, v, c)` with natural-number capacities, source `s`, sink `t` and target `K`. Well-formedness
requires every arc's endpoints to be distinct and below `n`, and `s, t < n` with `s ≠ t`.

The proof is derived here on top of `CSLibExt.Algorithms.Lean.Graph.EdmondsKarp` and
`CSLibExt.Algorithms.Lean.Graph.EdmondsKarpAugmentationBound`: a polynomial-time bitstring decider
verifies decodability and well-formedness, compresses the active vertices (`s`, `t` and endpoints
of listed arcs) into a duplicate-free list of length `V ≤ 2 |E| + 2`, merges parallel arcs into a
flat `V × V` capacity matrix, runs a padded shortest-augmenting-path loop on the natural-number
residual matrix that reaches the same fixed point as `V ^ 3` augmentation steps (sufficient by the
`(V ^ 3 - V) / 4` augmentation bound), and tests whether `K` plus the final residual row sum from
`s` is at most the initial capacity row sum from `s`. Every intermediate helper map is correct on
well-formed bitstring encodings as produced by `BitstringEncoding.bitEncode` (and on arbitrary
decodable inputs for `wfCheck`, `activeVertsBits`, and `compCapBits`).

## References

- [J. Edmonds and R. M. Karp, *Theoretical Improvements in Algorithmic Efficiency for Network Flow
  Problems* (pp. 248-264)][edmonds1972theoretical] (not read; unverified): polynomial-time
  maximum-flow algorithm by shortest augmenting paths.
- [L. R. Ford Jr. and D. R. Fulkerson, *Flows in Networks*][ford1962flows] (not read; unverified):
  network-flow formulation and augmenting-path framework.
-/

open Classical in
/-- **Max-flow decision problem.** The decision problem that accepts a bitstring $x$ exactly when
$x$ decodes, under the canonical bitstring encoding, to a tuple $(n, E, s, t, K)$ of a natural
number $n$, a list $E = (e_0, \dots, e_{m-1})$ of triples $e_j = (u_j, v_j, c_j)$ of natural
numbers and natural numbers $s$, $t$ and $K$ such that $u_j < n$, $v_j < n$ and $u_j \neq v_j$
for every $j < m$, $s < n$, $t < n$ and $s \neq t$, and there are natural numbers
$f_0, \dots, f_{m-1}$ with $f_j \le c_j$ for every $j < m$, with
$\sum_{j : v_j = v} f_j = \sum_{j : u_j = v} f_j$ for every $v < n$ other than $s$ and $t$, and
with $\sum_{j : u_j = s} f_j - \sum_{j : v_j = s} f_j \ge K$, where the subtraction is
truncated at $0$. Bitstrings that do not decode are rejected. -/
noncomputable def maxFlowDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ℕ × List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ) x with
  | some i => decide (
      (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.1 ≠ e.2.1) ∧
      i.2.2.1 < i.1 ∧ i.2.2.2.1 < i.1 ∧ i.2.2.1 ≠ i.2.2.2.1 ∧
      ∃ flow : List ℕ, flow.length = i.2.1.length ∧
        (∀ j < i.2.1.length, flow.getD j 0 ≤ (i.2.1.getD j (0, 0, 0)).2.2) ∧
        (∀ v < i.1, v ≠ i.2.2.1 → v ≠ i.2.2.2.1 →
          (Finset.range i.2.1.length).sum (fun j =>
            if (i.2.1.getD j (0, 0, 0)).2.1 = v then flow.getD j 0 else 0) =
          (Finset.range i.2.1.length).sum (fun j =>
            if (i.2.1.getD j (0, 0, 0)).1 = v then flow.getD j 0 else 0)) ∧
        (Finset.range i.2.1.length).sum (fun j =>
          if (i.2.1.getD j (0, 0, 0)).1 = i.2.2.1 then flow.getD j 0 else 0) -
        (Finset.range i.2.1.length).sum (fun j =>
          if (i.2.1.getD j (0, 0, 0)).2.1 = i.2.2.1 then flow.getD j 0 else 0) ≥
            i.2.2.2.2)
  | none => false

open Classical in
theorem maxFlowDec_eq (x : List Bool) :
    maxFlowDec x =
      match MetaMathlibExt.BitstringEncoding.bitDecode
          (α := ℕ × List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ) x with
      | some i => decide (
          (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.1 ≠ e.2.1) ∧
          i.2.2.1 < i.1 ∧ i.2.2.2.1 < i.1 ∧ i.2.2.1 ≠ i.2.2.2.1 ∧
          ∃ flow : List ℕ, flow.length = i.2.1.length ∧
            (∀ j < i.2.1.length, flow.getD j 0 ≤ (i.2.1.getD j (0, 0, 0)).2.2) ∧
            (∀ v < i.1, v ≠ i.2.2.1 → v ≠ i.2.2.2.1 →
              (Finset.range i.2.1.length).sum (fun j =>
                if (i.2.1.getD j (0, 0, 0)).2.1 = v then flow.getD j 0 else 0) =
              (Finset.range i.2.1.length).sum (fun j =>
                if (i.2.1.getD j (0, 0, 0)).1 = v then flow.getD j 0 else 0)) ∧
            (Finset.range i.2.1.length).sum (fun j =>
              if (i.2.1.getD j (0, 0, 0)).1 = i.2.2.1 then flow.getD j 0 else 0) -
            (Finset.range i.2.1.length).sum (fun j =>
              if (i.2.1.getD j (0, 0, 0)).2.1 = i.2.2.1 then flow.getD j 0 else 0) ≥
                i.2.2.2.2)
      | none => false := by rfl

private def edgeWF (n_b e_b : Bits) : Bool :=
  let u := firstFrame e_b
  let v := firstFrame (afterFrame e_b)
  decide (decodeNat u < decodeNat n_b) &&
  decide (decodeNat v < decodeNat n_b) &&
  !decide (decodeNat u = decodeNat v)

private def wfCheck (x : Bits) : Bool :=
  let n_b := firstFrame x
  let E_b := firstFrame (afterFrame x)
  let s_b := firstFrame (afterFrame (afterFrame x))
  let t_b := firstFrame (afterFrame (afterFrame (afterFrame x)))
  allF edgeWF n_b E_b &&
  decide (decodeNat s_b < decodeNat n_b) &&
  decide (decodeNat t_b < decodeNat n_b) &&
  !decide (decodeNat s_b = decodeNat t_b)

private def flowCheck (x : Bits) : Bool :=
  let E_b := firstFrame (afterFrame x)
  let s_b := firstFrame (afterFrame (afterFrame x))
  let t_b := firstFrame (afterFrame (afterFrame (afterFrame x)))
  let K_b := afterFrame (afterFrame (afterFrame (afterFrame x)))
  let vs_b := activeVertsBits E_b s_b t_b
  let V_b := countFramesBits vs_b
  let cap_b := compCapBits E_b vs_b V_b
  let res_b := ekLoopBits V_b cap_b
  let lhs_b := encodeNat (decodeNat K_b + decodeNat (sumRow0Bits V_b res_b))
  let rhs_b := sumRow0Bits V_b cap_b
  decide (decodeNat lhs_b ≤ decodeNat rhs_b)

private def maxFlowAlgo (x : Bits) : Bool :=
  (bitDecode (α := FlowInst) x).isSome && wfCheck x && flowCheck x

private theorem polyWfCheck : IsPolyTime wfCheck := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hn := hF
  have hE := hA.comp hF
  have hs := (hA.comp hA).comp hF
  have ht := (hA.comp (hA.comp hA)).comp hF
  have hedge : IsPolyTime fun z => edgeWF (firstFrame z) (afterFrame z) := by
    have hu := hA.comp hF
    have hv := (hA.comp hA).comp hF
    have h := combine Bool.and (combine Bool.and (polyNatLt hu hF) (polyNatLt hv hF))
      (polyNotB (polyNatEq hu hv))
    simpa only [edgeWF, Function.comp_def] using h
  have hall := polyAllF (P := edgeWF) hedge hn hE
  have h := combine Bool.and (combine Bool.and (combine Bool.and hall (polyNatLt hs hn))
    (polyNatLt ht hn)) (polyNotB (polyNatEq hs ht))
  simp only [Function.comp_def] at h
  exact h

private theorem polyFlowCheck : IsPolyTime flowCheck := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hE := hA.comp hF
  have hs := (hA.comp hA).comp hF
  have ht := (hA.comp (hA.comp hA)).comp hF
  have hK := hA.comp (hA.comp (hA.comp hA))
  have hvs := polyActiveVertsBits hE hs ht
  have hV := polyCountFramesBits hvs
  have hcap := polyCompCapBits hE hvs hV
  have hres := polyEkLoopBits hV hcap
  have hlhs := polyEncodeAdd hK (polySumRow0Bits hV hres)
  have hrhs := polySumRow0Bits hV hcap
  have h := polyNatLe hlhs hrhs
  simp only [Function.comp_def] at h
  exact h

private theorem polyMaxFlowAlgo : IsPolyTime maxFlowAlgo := by
  have hnat := polyDecodable_nat
  have h3 : PolyDecodable (ℕ × ℕ × ℕ) := polyDecodable_prod hnat (polyDecodable_prod hnat hnat)
  have hinst : PolyDecodable FlowInst :=
    polyDecodable_prod hnat (polyDecodable_prod (polyDecodable_list h3) h3)
  exact combine Bool.and (combine Bool.and (hinst _ polyId) polyWfCheck) polyFlowCheck

private theorem decode_inst_fields {x : Bits} {n s t K : ℕ} {E : List (ℕ × ℕ × ℕ)}
    (hx : bitDecode (α := FlowInst) x = some (n, E, s, t, K)) :
    bitDecode (firstFrame x) = some n ∧
    bitDecode (firstFrame (afterFrame x)) = some E ∧
    bitDecode (firstFrame (afterFrame (afterFrame x))) = some s ∧
    bitDecode (firstFrame (afterFrame (afterFrame (afterFrame x)))) = some t ∧
    bitDecode (afterFrame (afterFrame (afterFrame (afterFrame x)))) = some K := by
  obtain ⟨hn, h1⟩ := decode_pair_fields hx
  obtain ⟨hE, h2⟩ := decode_pair_fields h1
  obtain ⟨hs, h3⟩ := decode_pair_fields h2
  obtain ⟨ht, hK⟩ := decode_pair_fields h3
  exact ⟨hn, hE, hs, ht, hK⟩

private theorem wfCheck_spec {x : Bits} {n s t K : ℕ} {E : List (ℕ × ℕ × ℕ)}
    (hx : bitDecode (α := FlowInst) x = some (n, E, s, t, K)) :
    wfCheck x = true ↔ WellFormedInst (n, E, s, t, K) := by
  obtain ⟨hn, hE, hs, ht, -⟩ := decode_inst_fields hx
  have hn' : decodeNat (firstFrame x) = n := Option.some.inj hn
  have hs' : decodeNat (firstFrame (afterFrame (afterFrame x))) = s := Option.some.inj hs
  have ht' : decodeNat (firstFrame (afterFrame (afterFrame (afterFrame x)))) = t :=
    Option.some.inj ht
  have hall : allF edgeWF (firstFrame x) (firstFrame (afterFrame x)) =
      E.all fun e => decide (e.1 < n) && decide (e.2.1 < n) && !decide (e.1 = e.2.1) := by
    refine allF_decode hE fun b e hb => ?_
    obtain ⟨hu, hrest⟩ := decode_pair_fields hb
    obtain ⟨hv, -⟩ := decode_pair_fields hrest
    have hu' : decodeNat (firstFrame b) = e.1 := Option.some.inj hu
    have hv' : decodeNat (firstFrame (afterFrame b)) = e.2.1 := Option.some.inj hv
    simp [edgeWF, hn', hu', hv']
  unfold wfCheck
  rw [WellFormedInst_iff]
  dsimp only
  rw [hall, hn', hs', ht']
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    List.all_eq_true, and_assoc]

private theorem flowCheck_spec {x : Bits} {n s t K : ℕ} {E : List (ℕ × ℕ × ℕ)}
    (hx : bitDecode (α := FlowInst) x = some (n, E, s, t, K))
    (hWF : WellFormedInst (n, E, s, t, K)) :
    flowCheck x = true ↔ HasFlow (n, E, s, t, K) := by
  obtain ⟨-, hE, hs, ht, hK⟩ := decode_inst_fields hx
  have hK' : decodeNat (afterFrame (afterFrame (afterFrame (afterFrame x)))) = K :=
    Option.some.inj hK
  let vs := activeVerts E s t
  have hV : 2 ≤ vs.length := activeVerts_length_ge E s t
  have hV0 : 0 < vs.length := by omega
  let src : Fin vs.length := ⟨0, hV0⟩
  let snk : Fin vs.length := ⟨1, by omega⟩
  let cap := compCap E vs
  let Rfinal := (resStep vs.length src snk)^[vs.length ^ 3] cap
  have hvs := activeVertsBits_spec hE hs ht
  have hcnt := countFramesBits_bitEncode vs
  have hcap := compCapBits_spec hE vs
  have hek := ekLoopBits_spec hV cap
  have hsumR := sumRow0Bits_spec hV0 Rfinal
  have hsumC := sumRow0Bits_spec hV0 cap
  unfold flowCheck
  dsimp only
  rw [hvs, hcnt, hcap, hek, hsumR, hsumC, hK', decode_encodeNat, decode_encodeNat,
    decode_encodeNat, decide_eq_true_eq]
  exact (hasFlow_iff_resStep hWF).symm

private theorem maxFlowDec_eq_maxFlowAlgo : maxFlowDec = maxFlowAlgo := by
  classical
  funext x
  unfold maxFlowDec maxFlowAlgo
  cases hx : bitDecode (α := FlowInst) x with
  | none => simp
  | some i =>
    rcases i with ⟨n, E, s, t, K⟩
    simp only [Option.isSome_some, Bool.true_and]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.and_eq_true, wfCheck_spec hx]
    constructor
    · rintro ⟨h1, h2, h3, h4, hf⟩
      have hWF : WellFormedInst (n, E, s, t, K) := (WellFormedInst_iff _).mpr ⟨h1, h2, h3, h4⟩
      exact ⟨hWF, (flowCheck_spec hx hWF).mpr ((HasFlow_iff _).mpr hf)⟩
    · rintro ⟨hWF, hfl⟩
      have hWF' := (WellFormedInst_iff _).mp hWF
      exact ⟨hWF'.1, hWF'.2.1, hWF'.2.2.1, hWF'.2.2.2,
        (HasFlow_iff _).mp ((flowCheck_spec hx hWF).mp hfl)⟩

/-- **Max flow is in P (Edmonds-Karp).** The max-flow decision problem belongs to the complexity
class P. This is the problem of deciding, for a vertex count $n$, a list of edges joining
distinct vertices below $n$ with natural-number capacities, distinct vertices $s, t < n$ and a
target $K$, encoded as a bitstring, whether some flow in natural numbers that respects the
capacities and is conserved at every vertex other than $s$ and $t$ has net outflow from $s$ at
least $K$.

Source: J. Edmonds and R. M. Karp, "Theoretical
improvements in algorithmic efficiency for network flow problems", Journal of the ACM 19
(1972), 248-264; L. R. Ford Jr. and D. R. Fulkerson, Flows in Networks, Princeton
University Press, 1962. -/
public theorem max_flow_in_p :
    maxFlowDec ∈ MetaMathlibExt.ComplexityTheory.P := by
  change IsPolyTime maxFlowDec
  rw [maxFlowDec_eq_maxFlowAlgo]
  exact polyMaxFlowAlgo

end MetaMathlibExt.Complexity.KeyTheorems.MaxFlowInP
