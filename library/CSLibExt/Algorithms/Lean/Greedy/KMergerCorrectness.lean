/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.KMerger
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.Abel

/-!
# Successive batches of a k-merger

Started from `empty` on nondecreasing finite inputs, every call of `invoke h` returns the next
`batch h` records of the sorted merge of all the inputs, or all the remaining records when fewer
remain. This is the source's invariant of a k-merger, together with the case of a last, shorter
batch.

## Main statements

* `invoke_eq_take_drop_mergeSort`: after `n` calls from `empty`, the next call returns
  `(sorted.drop (n * batch h)).take (batch h)`, where `sorted` is the merge sort of the
  concatenated inputs.

## Implementation notes

The proof is by induction on the height. A call of a merger of height `h` from a valid state is
shown to emit the first `batch h` records of the sorted multiset of the records held in its rings
and in its inputs, to keep the other records, and to leave a valid state. The empty state is
valid.

Validity is stated through the *feed* of each ring: the ring's contents followed, in sorted
order, by the records that its left child holds or has yet to read. A layer is valid when its
left children are valid on their input groups, each feed is sorted, and its right child is valid
on the feeds.

The right child reads the rings, which may be proper prefixes of the feeds. A merger of height
`h` reads at most `batch h` records of each input, and the records it emits and the state it
reaches depend only on those records. Before every right-child call, each ring holds at least
`batch h` records or its whole feed, so the call emits the same records and reaches the same
state as it would on the feeds.

## References

* [M. Frigo, C. E. Leiserson, H. Prokop and S. Ramachandran, *Cache-Oblivious Algorithms*
  (§4, the k-merger invariant and Figure 3)][frigo1999cacheoblivious]
-/

namespace Cslib.Algorithms.Lean.KMerger

section Proof

variable {α σ : Type*}

/-! ### Sorted lists of multisets -/

private theorem sort_coe_of_pairwise [LinearOrder α] {l : List α}
    (hl : l.Pairwise (· ≤ ·)) : (l : Multiset α).sort = l := by
  rw [Multiset.coe_sort]
  exact List.mergeSort_eq_self _ hl

private theorem sort_drop [LinearOrder α] (M : Multiset α) (m : ℕ) :
    ((M.sort.drop m : List α) : Multiset α).sort = M.sort.drop m :=
  sort_coe_of_pairwise ((Multiset.pairwise_sort M _).sublist (List.drop_sublist _ _))

private theorem merge_eq_sort [LinearOrder α] {xs ys : List α}
    (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≤ ·)) :
    xs.merge ys (fun a b => decide (a ≤ b)) = ((xs : Multiset α) + ys).sort := by
  rw [Multiset.coe_add, ← Multiset.coe_eq_coe.2 (List.merge_perm_append _),
    sort_coe_of_pairwise (hx.merge hy)]

private theorem coe_flatten_ofFn : ∀ {k : ℕ} (f : Fin k → List α),
    (((List.ofFn f).flatten : List α) : Multiset α) = ∑ i, (f i : Multiset α)
  | 0, f => by simp
  | k + 1, f => by
    rw [List.ofFn_succ, List.flatten_cons, ← Multiset.coe_add, coe_flatten_ofFn,
      Fin.sum_univ_succ]

private theorem take_eq_take_of_le {l l' : List α} {m n : ℕ}
    (h : l.take n = l'.take n) (hm : m ≤ n) : l.take m = l'.take m := by
  have := congrArg (List.take m) h
  simpa [List.take_take, min_eq_left hm] using this

/-! ### Reindexing the inputs of a layer -/

private theorem sum_finProd {M : Type*} [AddCommMonoid M] {s t : ℕ} (f : Fin (s * t) → M) :
    ∑ ij, f ij = ∑ i, ∑ j, f (finProdFinEquiv (i, j)) := by
  rw [← Equiv.sum_comp finProdFinEquiv f, Fintype.sum_prod_type]

private theorem divNat_finProdFinEquiv {s t : ℕ} (i : Fin s) (j : Fin t) :
    (finProdFinEquiv (i, j)).divNat = i := by
  have := finProdFinEquiv.symm_apply_apply (i, j)
  rw [finProdFinEquiv_symm_apply] at this
  exact congrArg Prod.fst this

private theorem modNat_finProdFinEquiv {s t : ℕ} (i : Fin s) (j : Fin t) :
    (finProdFinEquiv (i, j)).modNat = j := by
  have := finProdFinEquiv.symm_apply_apply (i, j)
  rw [finProdFinEquiv_symm_apply] at this
  exact congrArg Prod.snd this

private theorem finProdFinEquiv_divNat_modNat {s t : ℕ} (ij : Fin (s * t)) :
    finProdFinEquiv (ij.divNat, ij.modNat) = ij := by
  rw [← finProdFinEquiv_symm_apply, Equiv.apply_symm_apply]

/-! ### Unfolding the device -/

private theorem binary_cons_cons [LinearOrder α] (n : ℕ) (x y : α) (xs ys : List α) :
    binary (n + 1) (x :: xs) (y :: ys) =
      if x ≤ y then
        (x :: (binary n xs (y :: ys)).1, (binary n xs (y :: ys)).2.1,
          (binary n xs (y :: ys)).2.2)
      else
        (y :: (binary n (x :: xs) ys).1, (binary n (x :: xs) ys).2.1,
          (binary n (x :: xs) ys).2.2) := rfl

private theorem supply_apply {s : ℕ} (q : ℕ) (run : Runner α σ s) (left : σ)
    (ring : Buffer α) (inputs : Streams α s) :
    supply q run left ring inputs =
      if ring.ready.length < q then
        (⟨ring.head, ring.ready ++ (run left inputs).1⟩, (run left inputs).2.1,
          (run left inputs).2.2)
      else (ring, left, inputs) := rfl

private theorem repeatCalls_succ {k : ℕ} (run : Runner α σ k) (n : ℕ) (st : σ)
    (xs : Streams α k) :
    repeatCalls run (n + 1) st xs =
      ((run st xs).1 ++ (repeatCalls run n (run st xs).2.1 (run st xs).2.2).1,
        (repeatCalls run n (run st xs).2.1 (run st xs).2.2).2.1,
        (repeatCalls run n (run st xs).2.1 (run st xs).2.2).2.2) := rfl

private theorem vector_get_ofFn {n : ℕ} (f : Fin n → α) : (Vector.ofFn f).get = f :=
  funext fun i => Vector.getElem_ofFn i.isLt

/-- The ring of left child `i` after its refill, the child's state, and its residual inputs. -/
private def cellOf {s : ℕ} (q : ℕ) (run : Runner α σ s) (layer : Layer α σ s)
    (inputs : Streams α (s * s)) (i : Fin s) : Buffer α × σ × Streams α s :=
  supply q run (layer.left i) (layer.rings i) fun j => inputs (finProdFinEquiv (i, j))

private theorem step_apply {s : ℕ} (q : ℕ) (run : Runner α σ s) (layer : Layer α σ s)
    (inputs : Streams α (s * s)) :
    step q run layer inputs =
      ((run layer.right fun i => (cellOf q run layer inputs i).1.ready).1,
        ⟨fun i => (cellOf q run layer inputs i).2.1,
          fun i => (cellOf q run layer inputs i).1.afterRead q
            ((run layer.right fun i => (cellOf q run layer inputs i).1.ready).2.2 i),
          (run layer.right fun i => (cellOf q run layer inputs i).1.ready).2.1⟩,
        fun ij => (cellOf q run layer inputs ij.divNat).2.2 ij.modNat) := by
  simp only [step, cellOf, vector_get_ofFn]

/-! ### Prefix safety -/

/-- A runner that only looks at the first `P` records of each input: on inputs that agree there,
it returns the same output and state and removes the same prefix, of length at most `P`. -/
private def Safe {k : ℕ} (P : ℕ) (run : Runner α σ k) : Prop :=
  ∀ (st : σ) (xs ys : Streams α k), (∀ i, (xs i).take P = (ys i).take P) →
    (run st xs).1 = (run st ys).1 ∧ (run st xs).2.1 = (run st ys).2.1 ∧
      ∀ i, ∃ c : List α, c.length ≤ P ∧ xs i = c ++ (run st xs).2.2 i ∧
        ys i = c ++ (run st ys).2.2 i

/-- The direct merge of at most `n` records depends only on the first `n` records of each
input. -/
private theorem safe_binary [LinearOrder α] (n : ℕ) (xs ys xs' ys' : List α)
    (hx : xs.take n = xs'.take n) (hy : ys.take n = ys'.take n) :
    (binary n xs ys).1 = (binary n xs' ys').1 ∧
      (∃ c : List α, c.length ≤ n ∧ xs = c ++ (binary n xs ys).2.1 ∧
        xs' = c ++ (binary n xs' ys').2.1) ∧
      ∃ c : List α, c.length ≤ n ∧ ys = c ++ (binary n xs ys).2.2 ∧
        ys' = c ++ (binary n xs' ys').2.2 := by
  induction n generalizing xs ys xs' ys' with
  | zero => exact ⟨rfl, ⟨[], by simp [binary]⟩, [], by simp [binary]⟩
  | succ n ih =>
    have hy₀ := hy
    cases xs with
    | nil =>
      obtain rfl : xs' = [] := by simpa using hx.symm
      refine ⟨by simpa [binary] using hy, ⟨[], by simp [binary]⟩, ys.take (n + 1), ?_⟩
      simp only [binary, List.take_append_drop, List.length_take]
      exact ⟨min_le_left _ _, trivial, by rw [hy, List.take_append_drop]⟩
    | cons x xs =>
      cases xs' with
      | nil => simp at hx
      | cons x' xs' =>
        simp only [List.take_succ_cons, List.cons.injEq] at hx
        obtain ⟨rfl, hx⟩ := hx
        cases ys with
        | nil =>
          obtain rfl : ys' = [] := by simpa using hy.symm
          refine ⟨?_, ⟨(x :: xs).take (n + 1), ?_⟩, [], by simp [binary]⟩
          · simp only [binary, List.take_succ_cons, hx]
          · simp only [binary, List.take_append_drop, List.length_take]
            refine ⟨min_le_left _ _, trivial, ?_⟩
            rw [List.take_succ_cons, hx, ← List.take_succ_cons, List.take_append_drop]
        | cons y ys =>
          cases ys' with
          | nil => simp at hy
          | cons y' ys' =>
            simp only [List.take_succ_cons, List.cons.injEq] at hy
            obtain ⟨rfl, hy⟩ := hy
            rw [binary_cons_cons, binary_cons_cons]
            by_cases hxy : x ≤ y
            · rw [ite_eq_left hxy, ite_eq_left hxy]
              obtain ⟨h1, ⟨c, hc, hc₁, hc₂⟩, d, hd, hd₁, hd₂⟩ :=
                ih xs (y :: ys) xs' (y :: ys') hx (take_eq_take_of_le hy₀ (Nat.le_succ n))
              exact ⟨by rw [h1], ⟨x :: c, by simp; omega, by simp [← hc₁], by simp [← hc₂]⟩,
                d, by omega, hd₁, hd₂⟩
            · rw [ite_eq_right hxy, ite_eq_right hxy]
              obtain ⟨h1, ⟨c, hc, hc₁, hc₂⟩, d, hd, hd₁, hd₂⟩ :=
                ih (x :: xs) ys (x :: xs') ys' (by
                  simpa [List.take_succ_cons, hx] using
                    take_eq_take_of_le (l := x :: xs) (l' := x :: xs') (n := n + 1)
                      (by simp [List.take_succ_cons, hx]) (Nat.le_succ n)) hy
              exact ⟨by rw [h1], ⟨c, by omega, hc₁, hc₂⟩,
                y :: d, by simp; omega, by simp [← hd₁], by simp [← hd₂]⟩

private theorem safe_invoke_zero [LinearOrder α] : Safe (batch 0) (invoke (α := α) 0) := by
  intro st xs ys hxy
  obtain ⟨h1, ⟨c, hc, hc₁, hc₂⟩, d, hd, hd₁, hd₂⟩ :=
    safe_binary 8 (xs (0 : Fin 2)) (xs (1 : Fin 2)) (ys (0 : Fin 2)) (ys (1 : Fin 2))
      (hxy (0 : Fin 2)) (hxy (1 : Fin 2))
  refine ⟨h1, rfl, fun i => ?_⟩
  by_cases hi : i.val = 0
  · obtain rfl : i = (0 : Fin 2) := Fin.ext hi
    exact ⟨c, hc, hc₁, hc₂⟩
  · have hlt : i.val < 2 := i.isLt
    obtain rfl : i = (1 : Fin 2) := Fin.ext (show i.val = 1 by omega)
    exact ⟨d, hd, hd₁, hd₂⟩

/-- A step reads its inputs only through single left-child calls, so it is as safe as the
child. -/
private theorem safe_step {s P : ℕ} {run : Runner α σ s} (q : ℕ) (hrun : Safe P run) :
    Safe P (step q run) := by
  intro layer xs ys hxy
  have hcell : ∀ i, (cellOf q run layer xs i).1 = (cellOf q run layer ys i).1 ∧
      (cellOf q run layer xs i).2.1 = (cellOf q run layer ys i).2.1 ∧
      ∀ j, ∃ c : List α, c.length ≤ P ∧
        xs (finProdFinEquiv (i, j)) = c ++ (cellOf q run layer xs i).2.2 j ∧
        ys (finProdFinEquiv (i, j)) = c ++ (cellOf q run layer ys i).2.2 j := by
    intro i
    simp only [cellOf, supply_apply]
    split_ifs
    · obtain ⟨h1, h2, h3⟩ := hrun (layer.left i) _ _ fun j => hxy (finProdFinEquiv (i, j))
      exact ⟨by rw [h1], h2, h3⟩
    · exact ⟨rfl, rfl, fun j => ⟨[], by simp⟩⟩
  have hready : (fun i => (cellOf q run layer xs i).1.ready) =
      fun i => (cellOf q run layer ys i).1.ready := funext fun i => by rw [(hcell i).1]
  rw [step_apply, step_apply]
  refine ⟨by simp only [hready], ?_, fun ij => ?_⟩
  · simp only [(hcell _).1, (hcell _).2.1]
  · obtain ⟨c, hc, h₁, h₂⟩ := (hcell ij.divNat).2.2 ij.modNat
    rw [finProdFinEquiv_divNat_modNat] at h₁ h₂
    exact ⟨c, hc, h₁, h₂⟩

/-- `n` calls of a runner that reads at most `P` records per input read at most `n * P`. -/
private theorem safe_repeat {k P : ℕ} {run : Runner α σ k} (hrun : Safe P run) :
    ∀ n, Safe (n * P) (repeatCalls run n)
  | 0 => fun _ _ _ _ => ⟨rfl, rfl, fun _ => ⟨[], by simp, rfl, rfl⟩⟩
  | n + 1 => by
    intro st xs ys hxy
    have e : (n + 1) * P = n * P + P := Nat.succ_mul n P
    obtain ⟨h1, h2, h3⟩ := hrun st xs ys fun i => take_eq_take_of_le (hxy i) (by omega)
    have hxy' : ∀ i, ((run st xs).2.2 i).take (n * P) = ((run st ys).2.2 i).take (n * P) := by
      intro i
      obtain ⟨c, hc, hx, hy⟩ := h3 i
      have := hxy i
      rw [hx, hy, List.take_append, List.take_append] at this
      exact take_eq_take_of_le (List.append_cancel_left this) (by omega)
    obtain ⟨g1, g2, g3⟩ := safe_repeat hrun n (run st xs).2.1 _ _ hxy'
    rw [repeatCalls_succ, repeatCalls_succ, ← h2]
    refine ⟨by rw [h1, g1], g2, fun i => ?_⟩
    obtain ⟨c, hc, hx, hy⟩ := h3 i
    obtain ⟨d, hd, hx', hy'⟩ := g3 i
    exact ⟨c ++ d, by simp; omega, by rw [hx, hx', List.append_assoc],
      by rw [hy, hy', List.append_assoc]⟩

/-- A merger of height `h` reads at most `batch h` records of each input. -/
private theorem safe_invoke [LinearOrder α] : ∀ h, Safe (batch h) (invoke (α := α) h)
  | 0 => safe_invoke_zero
  | h + 1 => by
    rw [batch_succ]
    exact safe_repeat (safe_step (batch h) (safe_invoke h)) (batch h)

/-! ### Correctness of each call -/

/-- From a state satisfying `V`, on sorted inputs, a call of `run` emits the first `m` records
of the sorted multiset of the held records `hc` and the input records, keeps the others as held
records and input suffixes, and leaves a state satisfying `V`. -/
private def Correct [LinearOrder α] {k : ℕ} (m : ℕ) (run : Runner α σ k)
    (hc : σ → Multiset α) (V : σ → Streams α k → Prop) : Prop :=
  ∀ (st : σ) (xs : Streams α k), V st xs → (∀ i, (xs i).Pairwise (· ≤ ·)) →
    (run st xs).1 = ((hc st + ∑ i, (xs i : Multiset α)).sort).take m ∧
      hc (run st xs).2.1 + ∑ i, ((run st xs).2.2 i : Multiset α) =
        ((((hc st + ∑ i, (xs i : Multiset α)).sort).drop m : List α) : Multiset α) ∧
      V (run st xs).2.1 (run st xs).2.2 ∧ ∀ i, (run st xs).2.2 i <:+ xs i

/-- Repeated correct calls emit consecutive slices of the sorted contents. -/
private theorem correct_repeat [LinearOrder α] {k m : ℕ} {run : Runner α σ k}
    {hc : σ → Multiset α} {V : σ → Streams α k → Prop} (hrun : Correct m run hc V) :
    ∀ n, Correct (n * m) (repeatCalls run n) hc V
  | 0 => fun st xs hV _ => by
    refine ⟨?_, ?_, hV, fun i => List.suffix_refl _⟩
    all_goals simp [repeatCalls]
  | n + 1 => fun st xs hV hs => by
    obtain ⟨h1, h2, h3, h4⟩ := hrun st xs hV hs
    obtain ⟨g1, g2, g3, g4⟩ := correct_repeat hrun n _ _ h3
      fun i => (hs i).sublist (h4 i).sublist
    rw [h2, sort_drop] at g1 g2
    have e : (n + 1) * m = m + n * m := (Nat.succ_mul n m).trans (Nat.add_comm _ _)
    rw [repeatCalls_succ]
    refine ⟨?_, ?_, g3, fun i => (g4 i).trans (h4 i)⟩
    · rw [h1, g1, ← List.take_add, e]
    · rw [g2, List.drop_drop, e]

/-- Records held by a layer: those held by its children and those in its rings. -/
private def layerHeld {s : ℕ} (hc : σ → Multiset α) (layer : Layer α σ s) : Multiset α :=
  ∑ i, (hc (layer.left i) + ((layer.rings i).ready : Multiset α)) + hc layer.right

/-- Records upstream of ring `i`: held by left child `i` or still in its inputs. -/
private def upstream {s : ℕ} (hc : σ → Multiset α) (layer : Layer α σ s)
    (xs : Streams α (s * s)) (i : Fin s) : Multiset α :=
  hc (layer.left i) + ∑ j, (xs (finProdFinEquiv (i, j)) : Multiset α)

/-- The feed of ring `i`: its contents, then the sorted upstream records. -/
private def feed [LinearOrder α] {s : ℕ} (hc : σ → Multiset α) (layer : Layer α σ s)
    (xs : Streams α (s * s)) (i : Fin s) : List α :=
  (layer.rings i).ready ++ (upstream hc layer xs i).sort

/-- The invariant of a layer: valid left children on their input groups, sorted feeds, and a
right child valid on the feeds. -/
private def LayerValid [LinearOrder α] {s : ℕ} (hc : σ → Multiset α)
    (V : σ → Streams α s → Prop) (layer : Layer α σ s) (xs : Streams α (s * s)) : Prop :=
  (∀ i, V (layer.left i) fun j => xs (finProdFinEquiv (i, j))) ∧
    (∀ i, (feed hc layer xs i).Pairwise (· ≤ ·)) ∧ V layer.right (feed hc layer xs)

/-- Records held in the internal rings of a merger. -/
private def held : (h : ℕ) → State α h → Multiset α
  | 0 => fun _ => 0
  | h + 1 => layerHeld (held h)

/-- The invariant of a merger of height `h` on its remaining inputs: `LayerValid` at every
level. -/
private def Valid [LinearOrder α] : (h : ℕ) → State α h → Streams α (arity h) → Prop
  | 0 => fun _ _ => True
  | h + 1 => LayerValid (held h) (Valid h)

/-- The direct merge emits a prefix of the merge of its inputs and keeps the rest. -/
private theorem binary_spec [LinearOrder α] (n : ℕ) (xs ys : List α) :
    (binary n xs ys).1 = (xs.merge ys fun a b => decide (a ≤ b)).take n ∧
      ((binary n xs ys).2.1.merge (binary n xs ys).2.2 fun a b => decide (a ≤ b)) =
        (xs.merge ys fun a b => decide (a ≤ b)).drop n ∧
      (binary n xs ys).2.1 <:+ xs ∧ (binary n xs ys).2.2 <:+ ys := by
  induction n generalizing xs ys with
  | zero => simp [binary]
  | succ n ih =>
    cases xs with
    | nil => simp [binary, List.drop_suffix]
    | cons x xs =>
      cases ys with
      | nil => simpa [binary] using (List.drop_suffix n xs).trans (List.suffix_cons x xs)
      | cons y ys =>
        rw [binary_cons_cons]
        by_cases hxy : x ≤ y
        · obtain ⟨h1, h2, h3, h4⟩ := ih xs (y :: ys)
          rw [ite_eq_left hxy, List.cons_merge_cons_pos _ _ _ (by simpa using hxy)]
          exact ⟨by rw [h1, List.take_succ_cons], by rw [h2, List.drop_succ_cons],
            h3.trans (List.suffix_cons _ _), h4⟩
        · obtain ⟨h1, h2, h3, h4⟩ := ih (x :: xs) ys
          rw [ite_eq_right hxy, List.cons_merge_cons_neg _ _ _ (by simpa using hxy)]
          exact ⟨by rw [h1, List.take_succ_cons], by rw [h2, List.drop_succ_cons],
            h3, h4.trans (List.suffix_cons _ _)⟩

private theorem correct_invoke_zero [LinearOrder α] :
    Correct (batch 0) (invoke (α := α) 0) (held 0) (Valid 0) := by
  intro st xs _ hs
  have hsum : ∀ r : Streams α (arity 0),
      ∑ i, (r i : Multiset α) = (r (0 : Fin 2) : Multiset α) + r (1 : Fin 2) :=
    fun r => Fin.sum_univ_two fun i : Fin 2 => (r i : Multiset α)
  obtain ⟨h1, h2, h3, h4⟩ := binary_spec 8 (xs (0 : Fin 2)) (xs (1 : Fin 2))
  have hm := merge_eq_sort (hs (0 : Fin 2)) (hs (1 : Fin 2))
  have hT : held 0 st + ∑ i, (xs i : Multiset α) =
      (xs (0 : Fin 2) : Multiset α) + xs (1 : Fin 2) := by
    rw [hsum]
    exact zero_add _
  refine ⟨?_, ?_, trivial, fun i => ?_⟩
  · rw [hT, ← hm]
    exact h1
  · rw [hT, ← hm, hsum, show batch 0 = 8 from rfl, ← h2,
      Multiset.coe_eq_coe.2 (List.merge_perm_append _), ← Multiset.coe_add]
    exact zero_add _
  · by_cases hi : i.val = 0
    · obtain rfl : i = (0 : Fin 2) := Fin.ext hi
      exact h3
    · have hlt : i.val < 2 := i.isLt
      obtain rfl : i = (1 : Fin 2) := Fin.ext (show i.val = 1 by omega)
      exact h4

/-- One step of a layer is correct for the layer invariant, given a correct and prefix-safe
child. -/
private theorem correct_step [LinearOrder α] {s q : ℕ} {run : Runner α σ s}
    {hc : σ → Multiset α} {V : σ → Streams α s → Prop}
    (hrun : Correct q run hc V) (hsafe : Safe q run) :
    Correct q (step q run) (layerHeld hc) (LayerValid hc V) := by
  intro layer xs hV hs
  obtain ⟨hVl, hfeed, hVr⟩ := hV
  set cell := cellOf q run layer xs with hcell
  -- The records upstream of each ring after its refill.
  set G : Fin s → Multiset α := fun i => hc (cell i).2.1 + ∑ j, ((cell i).2.2 j : Multiset α)
    with hG
  have key : ∀ i, (cell i).1.ready ++ (G i).sort = feed hc layer xs i ∧
      (q ≤ (cell i).1.ready.length ∨ G i = 0) ∧ V (cell i).2.1 (cell i).2.2 ∧
      ∀ j, (cell i).2.2 j <:+ xs (finProdFinEquiv (i, j)) := by
    intro i
    simp only [hG, hcell, cellOf, supply_apply]
    split_ifs with hlt
    · obtain ⟨h1, h2, h3, h4⟩ := hrun (layer.left i) _ (hVl i) fun j => hs _
      refine ⟨?_, ?_, h3, h4⟩
      · rw [h2, sort_drop, h1, List.append_assoc, List.take_append_drop]
        rfl
      · by_cases hle : q ≤ (upstream hc layer xs i).sort.length
        · left
          simp only [upstream] at hle
          rw [List.length_append, h1, List.length_take]
          omega
        · right
          rw [h2, List.drop_eq_nil_of_le (by simp only [upstream] at hle; omega)]
          rfl
    · exact ⟨rfl, Or.inl (not_lt.1 hlt), hVl i, fun j => List.suffix_refl _⟩
  -- The right child reads the rings as it would read the feeds behind them.
  have hagree : ∀ i, ((cell i).1.ready).take q = (feed hc layer xs i).take q := by
    intro i
    rw [← (key i).1]
    rcases (key i).2.1 with hle | h0
    · rw [List.take_append_of_le_length hle]
    · rw [h0, Multiset.sort_zero, List.append_nil]
  obtain ⟨e1, e2, e3⟩ := hsafe layer.right (fun i => (cell i).1.ready) (feed hc layer xs) hagree
  obtain ⟨f1, f2, f3, f4⟩ := hrun layer.right (feed hc layer xs) hVr hfeed
  have htotal : hc layer.right + ∑ i, (feed hc layer xs i : Multiset α) =
      layerHeld hc layer + ∑ ij, (xs ij : Multiset α) := by
    simp only [feed, upstream, layerHeld, ← Multiset.coe_add, Multiset.sort_eq, sum_finProd,
      Finset.sum_add_distrib]
    abel
  have hsuf : ∀ i, (run layer.right (feed hc layer xs)).2.2 i =
      (run layer.right fun i => (cell i).1.ready).2.2 i ++ (G i).sort := by
    intro i
    obtain ⟨c, -, hx, hy⟩ := e3 i
    rw [← (key i).1, hx, List.append_assoc] at hy
    exact List.append_cancel_left hy.symm
  have hfeed' : feed hc ⟨fun i => (cell i).2.1, fun i => (cell i).1.afterRead q
      ((run layer.right fun i => (cell i).1.ready).2.2 i),
      (run layer.right fun i => (cell i).1.ready).2.1⟩
      (fun ij => (cell ij.divNat).2.2 ij.modNat) = (run layer.right (feed hc layer xs)).2.2 := by
    funext i
    rw [hsuf i]
    simp only [feed, upstream, Buffer.afterRead, divNat_finProdFinEquiv, modNat_finProdFinEquiv,
      hG]
  rw [step_apply]
  refine ⟨?_, ?_, ?_, fun ij => ?_⟩
  · rw [e1, f1, htotal]
  · rw [← htotal, ← f2, ← e2]
    simp only [layerHeld, Buffer.afterRead, sum_finProd, divNat_finProdFinEquiv,
      modNat_finProdFinEquiv, hsuf, ← Multiset.coe_add, Multiset.sort_eq, hG,
      Finset.sum_add_distrib]
    abel
  · refine ⟨fun i => ?_, fun i => ?_, ?_⟩
    · simp only [divNat_finProdFinEquiv, modNat_finProdFinEquiv]
      exact (key i).2.2.1
    · rw [hfeed']
      exact (hfeed i).sublist (f4 i).sublist
    · rw [hfeed', e2]
      exact f3
  · have := (key ij.divNat).2.2.2 ij.modNat
    rwa [finProdFinEquiv_divNat_modNat] at this

/-- Each call of a merger of height `h` from a valid state emits the next `batch h` records. -/
private theorem correct_invoke [LinearOrder α] :
    ∀ h, Correct (batch h) (invoke (α := α) h) (held h) (Valid h)
  | 0 => correct_invoke_zero
  | h + 1 => by
    rw [batch_succ]
    exact correct_repeat (correct_step (correct_invoke h) (safe_invoke h)) (batch h)

private theorem held_empty : ∀ h, held h (empty α h) = 0
  | 0 => rfl
  | h + 1 => by
    change layerHeld (held h) (empty α (h + 1)) = 0
    simp [layerHeld, empty, held_empty h]

private theorem valid_empty [LinearOrder α] :
    ∀ h (xs : Streams α (arity h)), Valid h (empty α h) xs
  | 0, _ => trivial
  | h + 1, _ => ⟨fun _ => valid_empty h _, fun _ => Multiset.pairwise_sort _ _, valid_empty h _⟩

end Proof

/-- **Successive batches of a k-merger.** For height `h`, let `k = arity h = 2^(2^h)`.
Starting with empty internal buffers and `k` nondecreasing finite input streams, after
`n` invocations the next invocation returns the next `k³` records of their sorted merge,
with multiplicities preserved. If fewer records remain, it returns all of them (derived here:
the source does not treat a short final batch).

The device is the existing `invoke`: at `k = 2` it merges directly; at height `h + 1`,
its `arity h` persistent left children feed circular buffers of capacity `2 * batch h`
and one persistent right child. Each invocation makes `batch h` right-child calls,
refilling each buffer strictly below `batch h` by one left-child call before each.
Here `arity h = √k` and `batch h = k^(3/2)` for the parent. The existing `words`,
`leftBase`, `ringBase` and `rightBase` give the recursive contiguous buffer layout.
Both internal state and residual external streams are retained between calls.
Only the supported arities are specified; no rounding or padding convention is assumed.

Source: M. Frigo, C. E. Leiserson, H. Prokop and S. Ramachandran,
*Cache-oblivious algorithms*, Proceedings of the 40th Annual Symposium on Foundations
of Computer Science, 1999, §4, the k-merger invariant and Figure 3. -/
public theorem invoke_eq_take_drop_mergeSort {α : Type*} [LinearOrder α]
    (h n : ℕ) (inputs : Streams α (arity h))
    (hSorted : ∀ i, (inputs i).Pairwise (· ≤ ·)) :
    let prior := repeatCalls (invoke h) n (empty α h) inputs
    (invoke h prior.2.1 prior.2.2).1 =
      (((List.ofFn inputs).flatten.mergeSort (fun a b => decide (a ≤ b))).drop
        (n * batch h)).take (batch h) := by
  intro prior
  obtain ⟨-, h2, h3, h4⟩ :=
    correct_repeat (correct_invoke h) n (empty α h) inputs (valid_empty h inputs) hSorted
  obtain ⟨g1, -⟩ := correct_invoke h prior.2.1 prior.2.2 h3
    fun i => (hSorted i).sublist (h4 i).sublist
  rw [g1, h2, sort_drop, held_empty, zero_add, ← coe_flatten_ofFn, Multiset.coe_sort]

end Cslib.Algorithms.Lean.KMerger
