/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.KFoldCircuit
public import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Composition

/-!
# The $k$-fold threshold verifier is generated in polynomial time

The gate list of the $k$-fold threshold verifier (`kfoldGates`), as a function of the copy count
$k$, the threshold $T$, the register sizes $n$, $m$, $a$ and the gate list of one copy, has
polynomially many gates and is computed in polynomial time when $k$ and $n$ are polynomially
bounded in the length of the input. Every gate acts on two qubit indices obtained by binary
arithmetic. The fan-out, counter and output gates carry fixed auxiliary matrices; each copy of
the input verifier carries the input gates' own matrices, copied unchanged or with their entries
permuted when the relabelling reverses the order of a gate's two qubits. The lists are maps over
bounded ranges.

## Main results

* `Cslib.Complexity.Classes.QMA.kfoldGates_length_le`: the gate count of the $k$-fold verifier.
* `Cslib.Complexity.Classes.QMA.polyRaw_kfoldGates`: the gate list is raw polynomial-time in
  raw polynomial-time parameters with polynomially bounded $k$ and $n$.

Source: derived here; the circuit is the one of
`CSLibExt/Computability/Complexity/QMA/KFoldCircuit.lean`.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.TM2Composition (eval_mono)

set_option autoImplicit false

/-! ### Gate count -/

/-- **Gate count of the $k$-fold verifier.** The $k$-fold threshold-$T$ verifier built from a gate
list $g$ of one copy on $n$ input qubits has at most $k n + k |g| + 8 (k + 1)^2 + 1$ gates.

Source: derived here. -/
theorem kfoldGates_length_le (k T n m a : ℕ) (gs : List QGate) :
    (kfoldGates k T n m a gs).length ≤ k * n + k * gs.length + 8 * (k + 1) ^ 2 + 1 := by
  have h1 : (kfoldFanoutGates k n m a).length = k * n := by
    simp [kfoldFanoutGates, List.length_flatMap]
  have h2 : (kfoldCopyGates k n m a gs).length = k * gs.length := by
    simp [kfoldCopyGates, List.length_flatMap]
  have h3 := QuantumGates.thresholdCounterGates_length_le k T (kfoldCounterLayout k n m a)
  simp only [kfoldGates, List.length_append, List.length_singleton, h1, h2]
  omega

variable {α : Type} [BitstringEncoding α]

/-! ### Generic helpers -/

private theorem length_encode_fst_le {β : Type} [BitstringEncoding β] (p : α × β) :
    (bitEncode p.1).length ≤ (bitEncode p).length := by
  rw [PolyRaw.encode_prod, List.length_append, length_delimit]
  omega

-- A bound in the first component of a pair is a bound in the pair.
private theorem bound_fst {β : Type} [BitstringEncoding β] {f : α → ℕ} {r : Polynomial ℕ}
    (hr : ∀ a, f a ≤ r.eval (bitEncode a).length) (p : α × β) :
    f p.1 ≤ r.eval (bitEncode p).length :=
  (hr p.1).trans (eval_mono r (length_encode_fst_le p))

private theorem polyRaw_iteLt {β : Type} [BitstringEncoding β] {f g : α → ℕ} {x y : α → β}
    (hf : PolyRaw f) (hg : PolyRaw g) (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun a => if f a < g a then x a else y a) :=
  (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair hf hg) PolyRaw.natLt) hx hy).congr fun a => by simp

private theorem polyRaw_headD {β : Type} [BitstringEncoding β] (d : β) :
    PolyRaw (fun l : List β => l.headD d) := by
  refine ⟨fun s => if s.isEmpty then bitEncode d else FrameLoop.firstFrame s,
    FrameLoop.polyIte FrameLoop.polyIsEmpty
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst _) FrameLoop.polyFirstFrame,
    fun l => ?_⟩
  cases l with
  | nil => rfl
  | cons x l =>
    have hne : (delimit (bitEncode x) ++ bitEncode l).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, List.length_append, length_delimit]
      omega
    simp only [PolyRaw.encode_cons, hne, Bool.false_eq_true, ↓reduceIte,
      FrameLoop.firstFrame_delimit, List.headD_cons]

private theorem headD_take_one_drop {β : Type} (d : β) :
    ∀ (l : List β) (i : ℕ), ((l.drop i).take 1).headD d = l.getD i d := by
  intro l
  induction l with
  | nil => intro i; simp
  | cons x l ih =>
    intro i
    cases i with
    | zero => simp
    | succ i => simpa using ih i

private theorem polyRaw_getD {β : Type} [BitstringEncoding β] (d : β) :
    PolyRaw (fun p : List β × ℕ => p.1.getD p.2 d) :=
  (PolyRaw.comp PolyRaw.dropTakeOne (polyRaw_headD d)).congr fun p =>
    headD_take_one_drop d p.1 p.2

private theorem reverse_foldl_cons {β : Type} :
    ∀ (l c : List β), l.foldl (fun c a => (c, a).2 :: (c, a).1) c = l.reverse ++ c := by
  intro l
  induction l with
  | nil => intro c; rfl
  | cons x l ih => intro c; simp [ih]

private theorem length_encode_reverse {β : Type} [BitstringEncoding β] :
    ∀ l : List β, (bitEncode l.reverse).length = (bitEncode l).length := by
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.reverse_cons, PolyRaw.encode_append, List.length_append, ih,
      PolyRaw.encode_cons, PolyRaw.encode_nil, List.length_nil]
    omega

private theorem polyRaw_reverse {β : Type} [BitstringEncoding β] :
    PolyRaw (fun l : List β => l.reverse) := by
  have hf : PolyRaw (fun p : List β × β => p.2 :: p.1) := PolyRaw.cons PolyRaw.snd PolyRaw.fst
  have hfold := PolyRaw.foldl hf Polynomial.X (fun c l => by
    rw [reverse_foldl_cons, PolyRaw.encode_append, List.length_append, length_encode_reverse,
      PolyRaw.encode_pair, List.length_append, length_delimit, Polynomial.eval_X]
    omega)
  refine (PolyRaw.comp (PolyRaw.pair (PolyRaw.const []) PolyRaw.id) hfold).congr fun l => ?_
  simp only [reverse_foldl_cons, List.append_nil]

private theorem filter_flatMap_eq {β γ : Type} (p : β → Bool) (f : β → List γ) :
    ∀ l : List β, (l.filter p).flatMap f = l.flatMap (fun x => if p x then f x else []) := by
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : p x
    · simp [h, ih]
    · simp [h, ih]

/-! ### Gates on computed qubit indices -/

/-- **Controlled gates are raw polynomial-time in their qubits.** For a fixed $2 \times 2$
matrix $U$ of Gaussian rationals and raw polynomial-time maps $c, t : \alpha \to \mathbb{N}$, the
map sending $a$ to the gate $U$ on target $t(a)$ controlled by $c(a)$ is raw polynomial-time.

Source: derived here. -/
theorem polyRaw_controlledGate (U : Matrix (Fin 2) (Fin 2) QuantumGates.GRat) {c t : α → ℕ}
    (hc : PolyRaw c) (ht : PolyRaw t) :
    PolyRaw (fun a => QuantumGates.controlledGate U (c a) (t a)) :=
  (polyRaw_iteLt hc ht (PolyRaw.pair hc (PolyRaw.pair ht (PolyRaw.const _)))
    (PolyRaw.pair ht (PolyRaw.pair hc (PolyRaw.const _)))).congr fun _ => rfl

/-- **Embedded gates are raw polynomial-time in their qubits.** For a fixed $2 \times 2$ matrix
$U$ of Gaussian rationals and raw polynomial-time maps $c, t : \alpha \to \mathbb{N}$, the map
sending $a$ to the gate $U$ on qubit $c(a)$ with spectator $t(a)$ is raw polynomial-time.

Source: derived here. -/
theorem polyRaw_embeddedGate (U : Matrix (Fin 2) (Fin 2) QuantumGates.GRat) {c t : α → ℕ}
    (hc : PolyRaw c) (ht : PolyRaw t) :
    PolyRaw (fun a => QuantumGates.embeddedGate U (c a) (t a)) :=
  (polyRaw_iteLt hc ht (PolyRaw.pair hc (PolyRaw.pair ht (PolyRaw.const _)))
    (PolyRaw.pair ht (PolyRaw.pair hc (PolyRaw.const _)))).congr fun _ => rfl

private theorem swapConjEntries_eq (l : List (RatEnc × RatEnc)) :
    QuantumGates.swapConjEntries l =
      [0, 2, 1, 3, 8, 10, 9, 11, 4, 6, 5, 7, 12, 14, 13, 15].map
        (fun i => l.getD i ((false, 0, 1), (false, 0, 1))) := rfl

private theorem polyRaw_swapConjEntries :
    PolyRaw (fun l : List (RatEnc × RatEnc) => QuantumGates.swapConjEntries l) :=
  (PolyRaw.listMap (h := fun _ => [0, 2, 1, 3, 8, 10, 9, 11, 4, 6, 5, 7, 12, 14, 13, 15])
    (f := fun l i => l.getD i ((false, 0, 1), (false, 0, 1))) (PolyRaw.const _)
    (polyRaw_getD _)).congr fun l => (swapConjEntries_eq l).symm

-- A relabeled gate, given the relabeled indices of its two qubits.
private theorem polyRaw_relabel {u v : α → ℕ} {g : α → QGate} (hu : PolyRaw u) (hv : PolyRaw v)
    (hg : PolyRaw g) :
    PolyRaw (fun a => if u a < v a then (u a, v a, (g a).2.2)
      else (v a, u a, QuantumGates.swapConjEntries (g a).2.2)) := by
  have he : PolyRaw (fun a => (g a).2.2) := PolyRaw.comp (f := g) hg PolyRaw.snd_snd
  exact polyRaw_iteLt hu hv (PolyRaw.pair hu (PolyRaw.pair hv he))
    (PolyRaw.pair hv (PolyRaw.pair hu (PolyRaw.comp he polyRaw_swapConjEntries)))

private theorem polyRaw_kfoldCopyPos {K N M A I Q : α → ℕ} (hK : PolyRaw K) (hN : PolyRaw N)
    (hM : PolyRaw M) (hA : PolyRaw A) (hI : PolyRaw I) (hQ : PolyRaw Q) :
    PolyRaw (fun a => kfoldCopyPos (K a) (N a) (M a) (A a) (I a) (Q a)) := by
  have hbase : PolyRaw (fun a => N a + K a * M a + I a * (N a + A a)) :=
    PolyRaw.natAdd (PolyRaw.natAdd hN (PolyRaw.natMul hK hM))
      (PolyRaw.natMul hI (PolyRaw.natAdd hN hA))
  exact (polyRaw_iteLt hQ hN (PolyRaw.natAdd hbase hQ)
    (polyRaw_iteLt hQ (PolyRaw.natAdd hN hM)
      (PolyRaw.natAdd (PolyRaw.natAdd hN (PolyRaw.natMul hI hM)) (PolyRaw.natSub hQ hN))
      (PolyRaw.natAdd hbase (PolyRaw.natSub hQ hM)))).congr fun _ => rfl

/-! ### The layout of the threshold counter -/

/-- **Counter inputs of the $k$-fold layout**: input $i < k$ of the counter is the output qubit of
copy $i$. -/
theorem thresholdInputPos_kfoldCounterLayout (k n m a i : ℕ) :
    QuantumGates.thresholdInputPos k (kfoldCounterLayout k n m a) i =
      if i < k then kfoldCopyPos k n m a i 0 else 0 := by
  unfold QuantumGates.thresholdInputPos
  split_ifs with h
  · simp [kfoldCounterLayout, h]
  · rfl

/-- **Counter work cells of the $k$-fold layout**: work cell $j \le k$ follows the first work cell
consecutively. -/
theorem thresholdWorkPos_kfoldCounterLayout (k n m a j : ℕ) :
    QuantumGates.thresholdWorkPos k (kfoldCounterLayout k n m a) j =
      if j < k + 1 then kfoldWorkBase k n m a + j else 0 := by
  unfold QuantumGates.thresholdWorkPos QuantumGates.thresholdWork
  split_ifs with h
  · simp only [kfoldCounterLayout, Fin.val_natAdd, show ¬(k + 1 + j < k) by omega,
      show ¬(k + 1 + j = k) by omega, ↓reduceIte]
    congr 1
    omega
  · rfl

/-- **Counter target of the $k$-fold layout**: the last qubit of the register. -/
theorem thresholdTargetPos_kfoldCounterLayout (k n m a : ℕ) :
    QuantumGates.thresholdTargetPos k (kfoldCounterLayout k n m a) = kfoldTarget k n m a := by
  simp [QuantumGates.thresholdTargetPos, kfoldCounterLayout]

/-! ### Polynomial time -/

variable {K T N Mf Af : α → ℕ} {G : α → List QGate}

private theorem polyRaw_kfoldWorkBase (hK : PolyRaw K) (hN : PolyRaw N) (hM : PolyRaw Mf)
    (hA : PolyRaw Af) : PolyRaw (fun a => kfoldWorkBase (K a) (N a) (Mf a) (Af a)) :=
  (PolyRaw.natAdd (PolyRaw.natAdd hN (PolyRaw.natMul hK hM))
    (PolyRaw.natMul hK (PolyRaw.natAdd hN hA))).congr fun _ => rfl

private theorem polyRaw_kfoldTarget (hK : PolyRaw K) (hN : PolyRaw N) (hM : PolyRaw Mf)
    (hA : PolyRaw Af) : PolyRaw (fun a => kfoldTarget (K a) (N a) (Mf a) (Af a)) :=
  (PolyRaw.natAdd (polyRaw_kfoldWorkBase hK hN hM hA)
    (PolyRaw.natAdd hK (PolyRaw.const 1))).congr fun _ => rfl

-- The work cell position under the `k`-fold layout.
private theorem polyRaw_workPos (hK : PolyRaw K) (hN : PolyRaw N) (hM : PolyRaw Mf)
    (hA : PolyRaw Af) {J : α → ℕ} (hJ : PolyRaw J) :
    PolyRaw (fun a => QuantumGates.thresholdWorkPos (K a)
      (kfoldCounterLayout (K a) (N a) (Mf a) (Af a)) (J a)) :=
  (polyRaw_iteLt hJ (PolyRaw.natAdd hK (PolyRaw.const 1))
    (PolyRaw.natAdd (polyRaw_kfoldWorkBase hK hN hM hA) hJ) (PolyRaw.const 0)).congr fun _ =>
      (thresholdWorkPos_kfoldCounterLayout _ _ _ _ _).symm

private theorem polyRaw_inPos (hK : PolyRaw K) (hN : PolyRaw N) (hM : PolyRaw Mf)
    (hA : PolyRaw Af) {I : α → ℕ} (hI : PolyRaw I) :
    PolyRaw (fun a => QuantumGates.thresholdInputPos (K a)
      (kfoldCounterLayout (K a) (N a) (Mf a) (Af a)) (I a)) :=
  (polyRaw_iteLt hI hK (polyRaw_kfoldCopyPos hK hN hM hA hI (PolyRaw.const 0))
    (PolyRaw.const 0)).congr fun _ => (thresholdInputPos_kfoldCounterLayout _ _ _ _ _).symm

private theorem polyRaw_tripleGates :
    PolyRaw (fun t : ℕ × ℕ × ℕ => QuantumGates.thresholdTripleGates t) := by
  have hc : PolyRaw (fun t : ℕ × ℕ × ℕ => t.1) := PolyRaw.fst
  have hx : PolyRaw (fun t : ℕ × ℕ × ℕ => t.2.1) := PolyRaw.snd_fst
  have hy : PolyRaw (fun t : ℕ × ℕ × ℕ => t.2.2) := PolyRaw.snd_snd
  exact (PolyRaw.cons (polyRaw_controlledGate QuantumGates.xGate hy hx)
    (PolyRaw.cons (polyRaw_controlledGate QuantumGates.vGate hx hy)
    (PolyRaw.cons (polyRaw_controlledGate QuantumGates.xGate hc hx)
    (PolyRaw.cons (polyRaw_controlledGate QuantumGates.vDagGate hx hy)
    (PolyRaw.cons (polyRaw_controlledGate QuantumGates.xGate hc hx)
    (PolyRaw.cons (polyRaw_controlledGate QuantumGates.vGate hc hy)
    (PolyRaw.singleton (polyRaw_controlledGate QuantumGates.xGate hy hx)))))))).congr
    fun _ => rfl

-- The compute triples of the counter, with the inner range length made bounded.
private theorem thresholdComputeTriples_eq (k n m a : ℕ) :
    QuantumGates.thresholdComputeTriples k (kfoldCounterLayout k n m a) =
      (List.range k).flatMap fun i =>
        (List.range (if i + 1 < k then i + 1 else k)).reverse.map fun j =>
          (QuantumGates.thresholdInputPos k (kfoldCounterLayout k n m a) i,
            QuantumGates.thresholdWorkPos k (kfoldCounterLayout k n m a) j,
            QuantumGates.thresholdWorkPos k (kfoldCounterLayout k n m a) (j + 1)) := by
  unfold QuantumGates.thresholdComputeTriples QuantumGates.thresholdSwapTriples
  refine List.flatMap_congr fun i hi => ?_
  have hik := List.mem_range.mp hi
  rw [show (if i + 1 < k then i + 1 else k) = i + 1 by split_ifs <;> omega]

private theorem polyRaw_computeTriples (hK : PolyRaw K) (hN : PolyRaw N) (hM : PolyRaw Mf)
    (hA : PolyRaw Af) (r : Polynomial ℕ) (hKr : ∀ a, K a ≤ r.eval (bitEncode a).length) :
    PolyRaw (fun a => QuantumGates.thresholdComputeTriples (K a)
      (kfoldCounterLayout (K a) (N a) (Mf a) (Af a))) := by
  -- Context `(a, i)` for the outer index, then `((a, i), j)` for the inner one.
  have hK1 : PolyRaw (fun p : α × ℕ => K p.1) := PolyRaw.comp (f := Prod.fst) PolyRaw.fst hK
  have hN1 : PolyRaw (fun p : α × ℕ => N p.1) := PolyRaw.comp (f := Prod.fst) PolyRaw.fst hN
  have hM1 : PolyRaw (fun p : α × ℕ => Mf p.1) := PolyRaw.comp (f := Prod.fst) PolyRaw.fst hM
  have hA1 : PolyRaw (fun p : α × ℕ => Af p.1) := PolyRaw.comp (f := Prod.fst) PolyRaw.fst hA
  have hi : PolyRaw (fun p : α × ℕ => p.2) := PolyRaw.snd
  have hlen : PolyRaw (fun p : α × ℕ => if p.2 + 1 < K p.1 then p.2 + 1 else K p.1) :=
    polyRaw_iteLt (PolyRaw.natAdd hi (PolyRaw.const 1)) hK1
      (PolyRaw.natAdd hi (PolyRaw.const 1)) hK1
  have hlenr : ∀ p : α × ℕ, (if p.2 + 1 < K p.1 then p.2 + 1 else K p.1) ≤
      r.eval (bitEncode p).length := by
    intro p
    refine le_trans ?_ (bound_fst hKr p)
    split_ifs <;> omega
  have hinner : PolyRaw (fun q : (α × ℕ) × ℕ =>
      (QuantumGates.thresholdInputPos (K q.1.1)
          (kfoldCounterLayout (K q.1.1) (N q.1.1) (Mf q.1.1) (Af q.1.1)) q.1.2,
        QuantumGates.thresholdWorkPos (K q.1.1)
          (kfoldCounterLayout (K q.1.1) (N q.1.1) (Mf q.1.1) (Af q.1.1)) q.2,
        QuantumGates.thresholdWorkPos (K q.1.1)
          (kfoldCounterLayout (K q.1.1) (N q.1.1) (Mf q.1.1) (Af q.1.1)) (q.2 + 1))) := by
    have hK2 : PolyRaw (fun q : (α × ℕ) × ℕ => K q.1.1) :=
      PolyRaw.comp (f := Prod.fst) PolyRaw.fst hK1
    have hN2 : PolyRaw (fun q : (α × ℕ) × ℕ => N q.1.1) :=
      PolyRaw.comp (f := Prod.fst) PolyRaw.fst hN1
    have hM2 : PolyRaw (fun q : (α × ℕ) × ℕ => Mf q.1.1) :=
      PolyRaw.comp (f := Prod.fst) PolyRaw.fst hM1
    have hA2 : PolyRaw (fun q : (α × ℕ) × ℕ => Af q.1.1) :=
      PolyRaw.comp (f := Prod.fst) PolyRaw.fst hA1
    have hi2 : PolyRaw (fun q : (α × ℕ) × ℕ => q.1.2) :=
      PolyRaw.comp (f := Prod.fst) PolyRaw.fst PolyRaw.snd
    have hj2 : PolyRaw (fun q : (α × ℕ) × ℕ => q.2) := PolyRaw.snd
    exact PolyRaw.pair (polyRaw_inPos hK2 hN2 hM2 hA2 hi2)
      (PolyRaw.pair (polyRaw_workPos hK2 hN2 hM2 hA2 hj2)
        (polyRaw_workPos hK2 hN2 hM2 hA2 (PolyRaw.natAdd hj2 (PolyRaw.const 1))))
  have hlist : PolyRaw (fun p : α × ℕ =>
      ((List.range (if p.2 + 1 < K p.1 then p.2 + 1 else K p.1)).reverse.map fun j =>
        (QuantumGates.thresholdInputPos (K p.1)
            (kfoldCounterLayout (K p.1) (N p.1) (Mf p.1) (Af p.1)) p.2,
          QuantumGates.thresholdWorkPos (K p.1)
            (kfoldCounterLayout (K p.1) (N p.1) (Mf p.1) (Af p.1)) j,
          QuantumGates.thresholdWorkPos (K p.1)
            (kfoldCounterLayout (K p.1) (N p.1) (Mf p.1) (Af p.1)) (j + 1)))) :=
    PolyRaw.listMap (PolyRaw.comp (PolyRaw.range hlen r hlenr) polyRaw_reverse) hinner
  exact (PolyRaw.listFlatMap (PolyRaw.range hK r hKr) hlist).congr fun a =>
    (thresholdComputeTriples_eq _ _ _ _).symm

private theorem polyRaw_thresholdCounterGates (hK : PolyRaw K) (hT : PolyRaw T) (hN : PolyRaw N)
    (hM : PolyRaw Mf) (hA : PolyRaw Af) (r : Polynomial ℕ)
    (hKr : ∀ a, K a ≤ r.eval (bitEncode a).length) :
    PolyRaw (fun a => QuantumGates.thresholdCounterGates (K a) (T a)
      (kfoldCounterLayout (K a) (N a) (Mf a) (Af a))) := by
  have hCT := polyRaw_computeTriples hK hN hM hA r hKr
  have htg : PolyRaw (fun p : α × (ℕ × ℕ × ℕ) => QuantumGates.thresholdTripleGates p.2) :=
    PolyRaw.comp PolyRaw.snd polyRaw_tripleGates
  have hfwd := PolyRaw.listFlatMap (f := fun _ t => QuantumGates.thresholdTripleGates t) hCT htg
  have hbwd := PolyRaw.listFlatMap (f := fun _ t => QuantumGates.thresholdTripleGates t)
    (PolyRaw.comp hCT polyRaw_reverse) htg
  have htgt : PolyRaw (fun a => QuantumGates.thresholdTargetPos (K a)
      (kfoldCounterLayout (K a) (N a) (Mf a) (Af a))) :=
    (polyRaw_kfoldTarget hK hN hM hA).congr fun a =>
      (thresholdTargetPos_kfoldCounterLayout _ _ _ _).symm
  have hmark : PolyRaw (fun a => QuantumGates.thresholdMarkerGate (K a)
      (kfoldCounterLayout (K a) (N a) (Mf a) (Af a))) :=
    (polyRaw_embeddedGate QuantumGates.xGate (polyRaw_workPos hK hN hM hA (PolyRaw.const 0))
      htgt).congr fun _ => rfl
  -- The flip gates: a CNOT from every work cell at or above the threshold to the target.
  have hflip : PolyRaw (fun a => QuantumGates.thresholdFlipGates (K a) (T a)
      (kfoldCounterLayout (K a) (N a) (Mf a) (Af a))) := by
    have hK1 : PolyRaw (fun p : α × ℕ => K p.1) := PolyRaw.comp (f := Prod.fst) PolyRaw.fst hK
    have hN1 : PolyRaw (fun p : α × ℕ => N p.1) := PolyRaw.comp (f := Prod.fst) PolyRaw.fst hN
    have hM1 : PolyRaw (fun p : α × ℕ => Mf p.1) := PolyRaw.comp (f := Prod.fst) PolyRaw.fst hM
    have hA1 : PolyRaw (fun p : α × ℕ => Af p.1) := PolyRaw.comp (f := Prod.fst) PolyRaw.fst hA
    have hT1 : PolyRaw (fun p : α × ℕ => T p.1) := PolyRaw.comp (f := Prod.fst) PolyRaw.fst hT
    have hj : PolyRaw (fun p : α × ℕ => p.2) := PolyRaw.snd
    have htgt1 : PolyRaw (fun p : α × ℕ => QuantumGates.thresholdTargetPos (K p.1)
        (kfoldCounterLayout (K p.1) (N p.1) (Mf p.1) (Af p.1))) :=
          PolyRaw.comp (f := Prod.fst) PolyRaw.fst htgt
    have hgate : PolyRaw (fun p : α × ℕ =>
        if p.2 < T p.1 then ([] : List QGate) else
          [QuantumGates.controlledGate QuantumGates.xGate
            (QuantumGates.thresholdWorkPos (K p.1)
              (kfoldCounterLayout (K p.1) (N p.1) (Mf p.1) (Af p.1)) p.2)
            (QuantumGates.thresholdTargetPos (K p.1)
              (kfoldCounterLayout (K p.1) (N p.1) (Mf p.1) (Af p.1)))]) :=
      polyRaw_iteLt hj hT1 PolyRaw.nil (PolyRaw.singleton
        (polyRaw_controlledGate _ (polyRaw_workPos hK1 hN1 hM1 hA1 hj) htgt1))
    have hr1 : ∀ a, K a + 1 ≤ (r + 1).eval (bitEncode a).length := by
      intro a; simpa using hKr a
    refine (PolyRaw.listFlatMap (f := fun a j => if j < T a then ([] : List QGate) else
        [QuantumGates.controlledGate QuantumGates.xGate
          (QuantumGates.thresholdWorkPos (K a) (kfoldCounterLayout (K a) (N a) (Mf a) (Af a)) j)
          (QuantumGates.thresholdTargetPos (K a) (kfoldCounterLayout (K a) (N a) (Mf a) (Af a)))])
      (PolyRaw.range (PolyRaw.natAdd hK (PolyRaw.const 1)) _ hr1) hgate).congr fun a => ?_
    unfold QuantumGates.thresholdFlipGates QuantumGates.thresholdFlipCells
    rw [filter_flatMap_eq]
    unfold QuantumGates.thresholdWork
    refine List.flatMap_congr fun j _ => ?_
    by_cases h : j < T a
    · simp [h]
    · simp [h, Nat.le_of_not_lt h]
  exact (PolyRaw.cons hmark (PolyRaw.append hfwd (PolyRaw.append hflip
    (PolyRaw.append hbwd (PolyRaw.singleton hmark))))).congr fun _ => rfl

/-- **The $k$-fold threshold verifier is generated in polynomial time.** Let the copy count $K$,
the threshold $T$, the register sizes $N$, $M$, $A$ and the gate list $G$ of one copy be raw
polynomial-time functions of $a$, with $K(a)$ and $N(a)$ at most $r(|e(a)|)$ for a polynomial $r$
with natural-number coefficients, where $e$ is the canonical bitstring encoding. Then the gate
list of the $K(a)$-fold threshold-$T(a)$ verifier is raw polynomial-time in $a$.

Source: derived here. -/
theorem polyRaw_kfoldGates (hK : PolyRaw K) (hT : PolyRaw T) (hN : PolyRaw N) (hM : PolyRaw Mf)
    (hA : PolyRaw Af) (hG : PolyRaw G) (r : Polynomial ℕ)
    (hKr : ∀ a, K a ≤ r.eval (bitEncode a).length)
    (hNr : ∀ a, N a ≤ r.eval (bitEncode a).length) :
    PolyRaw (fun a => kfoldGates (K a) (T a) (N a) (Mf a) (Af a) (G a)) := by
  have hK1 : PolyRaw (fun p : α × ℕ => K p.1) := PolyRaw.comp (f := Prod.fst) PolyRaw.fst hK
  have hN1 : PolyRaw (fun p : α × ℕ => N p.1) := PolyRaw.comp (f := Prod.fst) PolyRaw.fst hN
  have hM1 : PolyRaw (fun p : α × ℕ => Mf p.1) := PolyRaw.comp (f := Prod.fst) PolyRaw.fst hM
  have hA1 : PolyRaw (fun p : α × ℕ => Af p.1) := PolyRaw.comp (f := Prod.fst) PolyRaw.fst hA
  have hG1 : PolyRaw (fun p : α × ℕ => G p.1) := PolyRaw.comp (f := Prod.fst) PolyRaw.fst hG
  have hi : PolyRaw (fun p : α × ℕ => p.2) := PolyRaw.snd
  -- Fan-out: for each copy `i` and input qubit `q`, a CNOT into the input slot of copy `i`.
  have hfan : PolyRaw (fun a => kfoldFanoutGates (K a) (N a) (Mf a) (Af a)) := by
    have hK2 : PolyRaw (fun q : (α × ℕ) × ℕ => K q.1.1) :=
      PolyRaw.comp (f := Prod.fst) PolyRaw.fst hK1
    have hN2 : PolyRaw (fun q : (α × ℕ) × ℕ => N q.1.1) :=
      PolyRaw.comp (f := Prod.fst) PolyRaw.fst hN1
    have hM2 : PolyRaw (fun q : (α × ℕ) × ℕ => Mf q.1.1) :=
      PolyRaw.comp (f := Prod.fst) PolyRaw.fst hM1
    have hA2 : PolyRaw (fun q : (α × ℕ) × ℕ => Af q.1.1) :=
      PolyRaw.comp (f := Prod.fst) PolyRaw.fst hA1
    have hi2 : PolyRaw (fun q : (α × ℕ) × ℕ => q.1.2) :=
      PolyRaw.comp (f := Prod.fst) PolyRaw.fst PolyRaw.snd
    have hq2 : PolyRaw (fun q : (α × ℕ) × ℕ => q.2) := PolyRaw.snd
    have hgate := polyRaw_controlledGate QuantumGates.xGate hq2
      (polyRaw_kfoldCopyPos hK2 hN2 hM2 hA2 hi2 hq2)
    have hinner := PolyRaw.listMap (f := fun (p : α × ℕ) (q : ℕ) =>
      QuantumGates.controlledGate QuantumGates.xGate q
        (kfoldCopyPos (K p.1) (N p.1) (Mf p.1) (Af p.1) p.2 q))
      (PolyRaw.range hN1 r (bound_fst hNr)) hgate
    exact (PolyRaw.listFlatMap (f := fun a i => (List.range (N a)).map fun q =>
      QuantumGates.controlledGate QuantumGates.xGate q
        (kfoldCopyPos (K a) (N a) (Mf a) (Af a) i q))
      (PolyRaw.range hK r hKr) hinner).congr fun _ => rfl
  -- Copies: the gates of copy `i`, relabeled to the registers of copy `i`.
  have hcopy : PolyRaw (fun a => kfoldCopyGates (K a) (N a) (Mf a) (Af a) (G a)) := by
    have hK2 : PolyRaw (fun q : (α × ℕ) × QGate => K q.1.1) :=
      PolyRaw.comp (f := Prod.fst) PolyRaw.fst hK1
    have hN2 : PolyRaw (fun q : (α × ℕ) × QGate => N q.1.1) :=
      PolyRaw.comp (f := Prod.fst) PolyRaw.fst hN1
    have hM2 : PolyRaw (fun q : (α × ℕ) × QGate => Mf q.1.1) :=
      PolyRaw.comp (f := Prod.fst) PolyRaw.fst hM1
    have hA2 : PolyRaw (fun q : (α × ℕ) × QGate => Af q.1.1) :=
      PolyRaw.comp (f := Prod.fst) PolyRaw.fst hA1
    have hi2 : PolyRaw (fun q : (α × ℕ) × QGate => q.1.2) :=
      PolyRaw.comp (f := Prod.fst) PolyRaw.fst PolyRaw.snd
    have hg2 : PolyRaw (fun q : (α × ℕ) × QGate => q.2) := PolyRaw.snd
    have hq1 : PolyRaw (fun q : (α × ℕ) × QGate => q.2.1) := PolyRaw.comp hg2 PolyRaw.fst
    have hq2 : PolyRaw (fun q : (α × ℕ) × QGate => q.2.2.1) :=
      PolyRaw.comp (f := fun q : (α × ℕ) × QGate => q.2) hg2 PolyRaw.snd_fst
    have hgate := polyRaw_relabel (polyRaw_kfoldCopyPos hK2 hN2 hM2 hA2 hi2 hq1)
      (polyRaw_kfoldCopyPos hK2 hN2 hM2 hA2 hi2 hq2) hg2
    have hgate' : PolyRaw (fun q : (α × ℕ) × QGate => QuantumGates.relabelGate
        (kfoldCopyPos (K q.1.1) (N q.1.1) (Mf q.1.1) (Af q.1.1) q.1.2) q.2) :=
      hgate.congr fun _ => rfl
    have hinner := PolyRaw.listMap (f := fun (p : α × ℕ) (g : QGate) => QuantumGates.relabelGate
      (kfoldCopyPos (K p.1) (N p.1) (Mf p.1) (Af p.1) p.2) g) hG1 hgate'
    exact (PolyRaw.listFlatMap (f := fun a i => (G a).map
      (QuantumGates.relabelGate (kfoldCopyPos (K a) (N a) (Mf a) (Af a) i)))
      (PolyRaw.range hK r hKr) hinner).congr fun _ => rfl
  have hcount := polyRaw_thresholdCounterGates hK hT hN hM hA r hKr
  have hswap : PolyRaw (fun a => outputSwap (kfoldTarget (K a) (N a) (Mf a) (Af a))) :=
    (PolyRaw.pair (PolyRaw.const 0) (PolyRaw.pair (polyRaw_kfoldTarget hK hN hM hA)
      (PolyRaw.const _))).congr fun _ => rfl
  exact (PolyRaw.append hfan (PolyRaw.append hcopy (PolyRaw.append hcount
    (PolyRaw.singleton hswap)))).congr fun _ => rfl

end Cslib.Complexity.Classes.QMA
