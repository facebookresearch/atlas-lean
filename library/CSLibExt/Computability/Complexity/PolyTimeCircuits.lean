/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolyTimeCircuits.Tableau
public import MathlibExt.Computability.TuringMachine.Composition

/-!
# Polynomial-time computable functions have polynomial-size circuits

For a polynomial-time computable predicate $R$ on pairs of bit lists there is a polynomial $q$
such that for every fixed first argument $x$ and every length $m$, the function
$r \mapsto R(x, r)$ on $\{0, 1\}^m$ is computed by a well-formed, mod-free flat circuit with at
most $q(|x| + m)$ gates (`exists_circuit_of_isPolyTime`). This is the step of the hardness versus
randomness argument that turns a probabilistic verifier with its input hardwired into a small
distinguisher circuit.

The circuit is the tableau of a machine computing $R$ within $T = p(n)$ steps on inputs of length
$n = 6|x| + 1 + 3m$: one one-hot row of bits per step, with stacks capped at height
$H = n + (T + 1) d + 1$ for the window depth $d$ (`Tableau.layer`, built on the table-driven step
of the Cook–Levin development), the first row a row of literals of $r$, and the output read from
the top cell of the output stack of the last row.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (§6.1,
  Theorem 6.7 and Remark 6.8)][arora2007complexity]
* [S. Vadhan, *Pseudorandomness* (§7.1.2, Theorem 7.5)][vadhan2012pseudorandomness]
-/

namespace Cslib.Complexity.PolyTimeCircuits

open _root_.Turing MetaMathlibExt Cslib.Complexity.CookLevin.Situation Cslib.Complexity.DenseSAT
  Polynomial

set_option autoImplicit false

private theorem length_encode_pair (x w : List Bool) :
    ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, w)).length =
      6 * x.length + 1 + 3 * w.length := by
  change (BitstringEncoding.delimit (BitstringEncoding.bitEncode x) ++
    BitstringEncoding.bitEncode w).length = _
  rw [List.length_append, BitstringEncoding.length_delimit, Converter.length_bitEncode_list,
    Converter.length_bitEncode_list]
  ring

-- The size polynomial: `2 + 2n + W + T (N + W N + W) + 1` with `T = p(6n + 1)`,
-- `H = 6n + 1 + (T + 1) d + 1` and `W = A₀ + K H g`, as a polynomial in `n`.
private noncomputable def sizePoly (A0 KK g N d : ℕ) (time : Polynomial ℕ) : Polynomial ℕ :=
  C 2 + C 2 * X +
    (C A0 + C KK * (C 6 * X + C 1 + (time.comp (C 6 * X + C 1) + 1) * C d + 1) * C g) +
    time.comp (C 6 * X + C 1) *
      (C N + (C A0 + C KK * (C 6 * X + C 1 + (time.comp (C 6 * X + C 1) + 1) * C d + 1) * C g) *
          C N +
        (C A0 + C KK * (C 6 * X + C 1 + (time.comp (C 6 * X + C 1) + 1) * C d + 1) * C g)) +
    C 1

private theorem size_le {A0 KK g N d : ℕ} {time : Polynomial ℕ} {lx m n T W : ℕ}
    (hn : n = 6 * lx + 1 + 3 * m) (hT : T = time.eval n)
    (hW : W = A0 + KK * (n + (T + 1) * d + 1) * g) :
    2 + 2 * m + W + T * (N + W * N + W) + 1 ≤ (sizePoly A0 KK g N d time).eval (lx + m) := by
  have h0 : m ≤ lx + m := by omega
  have h1 : n ≤ 6 * (lx + m) + 1 := by omega
  have h2 : T ≤ time.eval (6 * (lx + m) + 1) := hT ▸ TM2Composition.eval_mono time h1
  have h3 : W ≤ A0 + KK * (6 * (lx + m) + 1 + (time.eval (6 * (lx + m) + 1) + 1) * d + 1) * g := by
    rw [hW]; gcongr
  simp only [sizePoly, eval_add, eval_mul, eval_C, eval_X, eval_comp, eval_one]
  gcongr

open MetaMathlibExt.ComplexityTheory Cslib.Complexity.Classes Cslib.Complexity.NisanWigderson in
/-- **Polynomial-time computable functions have polynomial-size circuits.** Let $R$ be a
polynomial-time computable predicate on pairs of bit lists. Then there is a polynomial $q$ with
natural-number coefficients such that for every bit list $x$ and every $m \in \mathbb{N}$ some
well-formed, mod-free flat circuit on $m$ inputs with at most $q(|x| + m)$ gates computes the
function $r \mapsto R(x, r)$ on $\{0, 1\}^m$: on every assignment $r$ its last gate has the value
$R(x, (r_0, \dots, r_{m-1}))$.

Source: [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (§6.1, Theorem 6.7
and Remark 6.8)][arora2007complexity], for languages in P; the form with the first argument fixed
and the size bound in $|x| + m$ is derived here. -/
public theorem exists_circuit_of_isPolyTime {R : List Bool × List Bool → Bool}
    (hR : IsPolyTime R) :
    ∃ q : Polynomial ℕ, ∀ (x : List Bool) (m : ℕ), ∃ C : List (ACGate m),
      IsCircuit C ∧ C.length ≤ q.eval (x.length + m) ∧
      Computes C (fun r => R (x, List.ofFn r)) := by
  obtain ⟨h⟩ := hR
  let M := h.tm
  let E := Enc.ofFinTM2 M
  refine ⟨sizePoly E.A0 E.KK E.g E.N (depth M) h.time, fun x m => ?_⟩
  let n := 6 * x.length + 1 + 3 * m
  let T := h.time.eval n
  let H := capH n T (depth M)
  let P := Converter.encFst x ++ [false]
  let ι := h.inputAlphabet.invFun
  let ι₁ := h.outputAlphabet.invFun
  let L := Tableau.layer E H
  let out := Tableau.pos E H (E.kc M.k₁) 0 (E.enc M.k₁ (ι₁ true))
  have hdH : depth M ≤ H := depth_le_capH M n T
  have hH0 : 0 < H := by simp only [H, capH]; omega
  have hout : out < L.W :=
    Tableau.pos_lt E (E.kc_lt _) hH0 (Tableau.enc_ofFinTM2_lt _ _)
  have hsit := Tableau.layer_sit_lt E hdH
  have hterm := Tableau.layer_term_lt E H
  refine ⟨L.circuit m (Tableau.initLit E H P m ι) T out, Layer.isCircuit_circuit hsit hterm hout,
    ?_, ?_⟩
  · rw [Layer.length_circuit]
    exact size_le (W := L.W) rfl rfl rfl
  · intro a
    rw [Layer.computes_circuit hsit hterm hout a]
    congr 1
    let s := (P ++ Converter.encSnd (List.ofFn a)).map ι
    have henc : (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode
        (x, List.ofFn a) = P ++ Converter.encSnd (List.ofFn a) := by
      rw [Converter.bitEncode_pair_eq]
      simp [P]
    have hlen : (P ++ Converter.encSnd (List.ofFn a)).length = n := by
      rw [← henc, length_encode_pair, List.length_ofFn]
    have hs : s.length = n := by simp only [s, List.length_map, hlen]
    have hcap : ∀ t ≤ T, ∀ k, ((runI M (initList M s) t).stk k).length ≤ H - depth M :=
      fun t ht k => capH_height s hs.le ht k
    have hrun := Tableau.run_rowOf E s hdH hcap _
      (fun p _ => Tableau.eval_initLit E H P ι a p) T le_rfl out hout
    have hT := h.outputsFun (x, List.ofFn a)
    rw [henc, hlen] at hT
    have hfin : runI M (initList M s) T = haltList M [ι₁ (R (x, List.ofFn a))] :=
      runI_haltList M s _ hT le_rfl
    have hgood : E.Good (haltList M [ι₁ (R (x, List.ofFn a))]) := hfin ▸ E.run_good s T
    change L.run (fun p => (Tableau.initLit E H P m ι p).eval a) T out = _
    rw [hrun, hfin]
    exact Tableau.rowOf_haltList hH0 ι₁ (fun b b' hb => h.outputAlphabet.symm.injective hb) _
      hgood

end Cslib.Complexity.PolyTimeCircuits
