/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Eval.Macros
public import Mathlib.Data.List.FinRange
public import Mathlib.Tactic.Linarith
public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Basic

/-!
# Tables of tuples and their enumeration

* `allTuples n j`: all `j`-tuples of numbers below `n`, in increasing order of their base-`n`
  value `Nat.ofDigits n (w.map Fin.val) = ∑ i, w i * n ^ i` (which is `tupleVal` of the tuple,
  `tupleVal_eq_ofDigits`); the entry of a list over `allTuples n j` at that value is the value
  at `w` (`getD_allTuples`).
* `enumTuples`: nested loops over slot registers running a body once per tuple, in that order;
  when the body pushes one bit per tuple on a register, that register receives the reversed
  table (`exec_enumTuples`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.StackProg

open Function

/-- **All tuples of vertices.** The list of all tuples $(w_0, \dots, w_{j-1})$ of numbers below
$n$, ordered by the value $\sum_i w_i n^i$: for $j + 1$ coordinates, the last coordinate runs
outermost over $0, \dots, n - 1$ and the first $j$ coordinates innermost. -/
def allTuples (n : ℕ) : ℕ → List (List (Fin n))
  | 0 => [[]]
  | j + 1 => (List.finRange n).flatMap fun v => (allTuples n j).map (· ++ [v])

theorem ofDigits_map_lt {n : ℕ} (w : List (Fin n)) :
    Nat.ofDigits n (w.map Fin.val) < n ^ w.length := by
  rw [← List.length_map (f := Fin.val)]
  exact ofDigits_lt_pow _ fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    exact a.isLt

theorem tupleVal_eq_ofDigits {n : ℕ} : ∀ {d : ℕ} (w : Fin d → Fin n),
    tupleVal w = Nat.ofDigits n ((List.ofFn w).map Fin.val)
  | 0, w => by simp [tupleVal]
  | d + 1, w => by
      rw [List.ofFn_succ, List.map_cons, Nat.ofDigits_cons, ← tupleVal_eq_ofDigits, tupleVal,
        tupleVal, Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring

theorem length_allTuples (n : ℕ) : ∀ j, (allTuples n j).length = n ^ j
  | 0 => rfl
  | j + 1 => by
      rw [allTuples, List.length_flatMap]
      simp only [List.length_map, length_allTuples n j]
      rw [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul, pow_succ,
        mul_comm]

theorem getElem?_flatMap_const {α β : Type*} (f : α → List β) (c : ℕ)
    (hf : ∀ a, (f a).length = c) :
    ∀ (L : List α) (i q : ℕ), q < c → (L.flatMap f)[i * c + q]? = L[i]?.bind fun a => (f a)[q]?
  | [], i, q, _ => by simp
  | a :: L, 0, q, hq => by
      rw [List.flatMap_cons, List.getElem?_append_left (by rw [hf]; omega)]
      simp
  | a :: L, i + 1, q, hq => by
      rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith), hf,
        show (i + 1) * c + q - c = i * c + q by rw [Nat.succ_mul]; omega,
        getElem?_flatMap_const f c hf L i q hq]
      simp

theorem allTuples_index {n : ℕ} : ∀ (w : List (Fin n)),
    (allTuples n w.length)[Nat.ofDigits n (w.map Fin.val)]? = some w := by
  intro w
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w v ih =>
      rw [List.length_append, List.length_singleton, allTuples, List.map_append,
          Nat.ofDigits_append,
        List.length_map, List.map_singleton, Nat.ofDigits_singleton,
        show Nat.ofDigits n (w.map Fin.val) + n ^ w.length * v.val =
          v.val * n ^ w.length + Nat.ofDigits n (w.map Fin.val) by ring,
        getElem?_flatMap_const _ (n ^ w.length) (fun _ => by simp [length_allTuples])
          _ _ _ (ofDigits_map_lt w)]
      simp [ih]

theorem getD_allTuples {n : ℕ} (F : List (Fin n) → Bool) (w : List (Fin n)) :
    ((allTuples n w.length).map F).getD (Nat.ofDigits n (w.map Fin.val)) false = F w := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, allTuples_index]
  rfl

/-- **Enumerating tuples.** For slot registers $\sigma(0), \sigma(1), \dots$: with no slot, run
the body; with slots $\sigma(0), \dots, \sigma(j)$, clear $\sigma(j)$ and then, in a loop over
register $r_n$ (of length $n$), enumerate the slots $\sigma(0), \dots, \sigma(j - 1)$ and add a unit
to $\sigma(j)$. The body runs once for every tuple of values below $n$, in increasing order of
$\sum_i w_i n^i$. -/
def enumTuples (rn : ℕ) (sl : ℕ → ℕ) : ℕ → Program → Program
  | 0, p => p
  | j + 1, p =>
      .seq (clearReg rn (sl j)) (.loop rn (.seq (enumTuples rn sl j p) (.push true (sl j))))

theorem noWrite_enumTuples {rn r : ℕ} {sl : ℕ → ℕ} (hsl : ∀ i, sl i ≠ r) {p : Program}
    (hp : NoWrite r p) :
    ∀ j, NoWrite r (enumTuples rn sl j p)
  | 0 => hp
  | j + 1 => ⟨hsl j, noWrite_enumTuples hsl hp j, hsl j⟩

theorem loopsOver_enumTuples {rn : ℕ} {sl : ℕ → ℕ} {p : Program} (hp : LoopsOver rn p) :
    ∀ j, LoopsOver rn (enumTuples rn sl j p)
  | 0 => hp
  | j + 1 => ⟨⟨rfl, trivial⟩, rfl, loopsOver_enumTuples hp j, trivial⟩

theorem regsBelow_enumTuples {rn m : ℕ} {sl : ℕ → ℕ} (hrn : rn < m) (hsl : ∀ i, sl i < m)
    {p : Program}
    (hp : RegsBelow m p) : ∀ j, RegsBelow m (enumTuples rn sl j p)
  | 0 => hp
  | j + 1 => ⟨⟨hrn, hsl j⟩, hrn, regsBelow_enumTuples hrn hsl hp j, hsl j⟩

theorem take_succ_finRange {n v : ℕ} (hv : v < n) :
    (List.finRange n).take (v + 1) = (List.finRange n).take v ++ [⟨v, hv⟩] := by
  rw [List.take_add_one]
  congr 1
  simp [List.getElem?_eq_getElem (show v < (List.finRange n).length by simpa using hv)]

theorem exec_enumTuples {rn new : ℕ} {sl : ℕ → ℕ} (hsl : Injective sl) (hrn : ∀ i, sl i ≠ rn)
    (hnew : ∀ i, sl i ≠ new) (hrnnew : rn ≠ new) {body : Program} (n : ℕ) :
    ∀ (j : ℕ) (s₀ : State) (F : List (Fin n) → Bool), (s₀ rn).length = n →
      (∀ i, i < j → (s₀ (sl i)).length ≤ n) →
      (∀ (s : State) (w : List (Fin n)), w.length = j →
        (∀ r, (∀ i, i < j → r ≠ sl i) → r ≠ new → s r = s₀ r) →
        (∀ i (h : i < w.length), s (sl i) = List.replicate w[i].val true) →
        exec body s = update s new (F w :: s new)) →
      exec (enumTuples rn sl j body) s₀ new = ((allTuples n j).map F).reverse ++ s₀ new ∧
        (∀ i, i < j → (exec (enumTuples rn sl j body) s₀ (sl i)).length ≤ n) ∧
        ∀ r, (∀ i, i < j → r ≠ sl i) → r ≠ new → exec (enumTuples rn sl j body) s₀ r = s₀ r
  | 0, s₀, F, _, _, hbody => by
      have h := hbody s₀ [] rfl (fun _ _ _ => rfl) (fun i h => absurd h (by simp))
      refine ⟨?_, fun i hi => absurd hi (by omega), fun r _ hr => ?_⟩
      · rw [enumTuples, h, update_self]; simp [allTuples]
      · rw [enumTuples, h, update_of_ne hr]
  | j + 1, s₀, F, hn, hsl0, hbody => by
      have hs₁ := exec_clearReg (rn := rn) (a := sl j) (s := s₀)
          (by rw [hn]; exact hsl0 j (by omega))
      obtain ⟨X, hX⟩ : ∃ X : Program, X = .seq (enumTuples rn sl j body) (.push true (sl j)) :=
          ⟨_, rfl⟩
      have hE : exec (enumTuples rn sl (j + 1) body) s₀ =
          (exec X)^[n] (update s₀ (sl j) []) := by
        rw [enumTuples, exec_seq, hs₁, exec_loop, ← hX, update_of_ne (hrn j).symm, hn]
      -- the blocks written after `v` rounds
      obtain ⟨blk, hblk⟩ : ∃ blk : ℕ → List Bool, blk = fun v => ((List.finRange n).take v).flatMap
          fun u => (allTuples n j).map fun w => F (w ++ [u]) := ⟨_, rfl⟩
      have inv : ∀ v, v ≤ n → (exec X)^[v] (update s₀ (sl j) []) (sl j) =
            List.replicate v true ∧
          (exec X)^[v] (update s₀ (sl j) []) new = (blk v).reverse ++ s₀ new ∧
          (∀ i, i < j → ((exec X)^[v] (update s₀ (sl j) []) (sl i)).length ≤ n) ∧
          ∀ r, (∀ i, i < j + 1 → r ≠ sl i) → r ≠ new →
            (exec X)^[v] (update s₀ (sl j) []) r = s₀ r := by
        intro v
        induction v with
        | zero =>
            intro _
            refine ⟨by simp, ?_, fun i hi => ?_, fun r hr hr' => ?_⟩
            · simp [update_of_ne (hnew j).symm, hblk]
            · rw [iterate_zero_apply, update_of_ne (fun e => by have := hsl e; omega)]
              exact hsl0 i (by omega)
            · rw [iterate_zero_apply, update_of_ne (hr j (by omega))]
        | succ v ih =>
            intro hv
            obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
            set s := (exec X)^[v] (update s₀ (sl j) []) with hs
            have hsrn : s rn = s₀ rn := h4 rn (fun i _ => (hrn i).symm) hrnnew
            have hv' : v < n := by omega
            obtain ⟨e1, e2, e3⟩ := exec_enumTuples (body := body) hsl hrn hnew hrnnew n j s
              (fun w => F (w ++ [⟨v, hv'⟩])) (by rw [hsrn, hn]) h3
              (fun s' w hw hfr hsl' => by
                refine hbody s' (w ++ [⟨v, hv'⟩]) (by simp [hw]) (fun r hr hr' => ?_)
                  (fun i hi => ?_)
                · rw [hfr r (fun i hi => hr i (by omega)) hr']
                  exact h4 r hr hr'
                · rcases Nat.lt_or_ge i w.length with hi' | hi'
                  · rw [List.getElem_append_left hi']; exact hsl' i hi'
                  · obtain rfl : i = w.length := by simp at hi; omega
                    rw [List.getElem_append_right (le_refl _)]
                    simp only [Nat.sub_self, List.getElem_cons_zero]
                    rw [hfr (sl w.length) (fun i hi e => by have := hsl e; omega)
                      (hnew _), hw, h1])
            have hsucc : (exec X)^[v + 1] (update s₀ (sl j) []) =
                update (exec (enumTuples rn sl j body) s) (sl j)
                  (true :: exec (enumTuples rn sl j body) s (sl j)) := by
              rw [iterate_succ_apply', ← hs, hX, exec_seq, exec_push]
            have hslj : exec (enumTuples rn sl j body) s (sl j) = s (sl j) :=
              e3 _ (fun i hi e => by have := hsl e; omega) (hnew j)
            rw [hsucc]
            refine ⟨?_, ?_, fun i hi => ?_, fun r hr hr' => ?_⟩
            · rw [update_self, hslj, h1]; rfl
            · rw [update_of_ne (hnew j).symm, e1, h2, hblk]
              simp only
              rw [take_succ_finRange hv', List.flatMap_append,
                List.flatMap_singleton, List.reverse_append, List.append_assoc]
            · rw [update_of_ne (fun e => by have := hsl e; omega)]
              exact e2 i hi
            · rw [update_of_ne (hr j (by omega)), e3 r (fun i hi => hr i (by omega)) hr']
              exact h4 r hr hr'
      obtain ⟨h1, h2, h3, h4⟩ := inv n le_rfl
      rw [hE]
      refine ⟨?_, fun i hi => ?_, h4⟩
      · rw [h2, hblk]
        simp only [List.take_of_length_le (show (List.finRange n).length ≤ n by simp), allTuples,
          List.map_flatMap, List.map_map]
        rfl
      · rcases Nat.lt_or_ge i j with hij | hij
        · exact h3 i hij
        · rw [show i = j by omega, h1, List.length_replicate]

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.StackProg
