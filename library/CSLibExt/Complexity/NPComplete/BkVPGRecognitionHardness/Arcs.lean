/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Between

/-!
# Cyclic chains of arcs

Three or more arcs that each end where the next one starts, consecutive ones meeting only there and
non-consecutive ones disjoint, close into a simple loop. A path meeting two sets has a sub-path
from one to the other whose inner points avoid both.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition

/- Joining lists that each start where the previous one ends, each common point written once: if
every list but the last has at least two points, the steps are those of the lists. -/
private theorem steps_chain : ∀ (As : List (List (ℕ × ℕ))) (B : List (ℕ × ℕ)),
    (∀ A ∈ As, 2 ≤ A.length) →
    (As ++ [B]).IsChain (fun X Y => Y.head? = X.getLast?) →
    steps ((As.map List.dropLast).flatten ++ B) = (As.map steps).flatten ++ steps B
  | [], B, _, _ => by simp
  | A :: As, B, hne, hc => by
    have hA := hne A List.mem_cons_self
    have hAne : A ≠ [] := by intro e; simp [e] at hA
    have ih := steps_chain As B (fun X hX => hne X (List.mem_cons_of_mem _ hX))
      (List.isChain_cons.mp hc).2
    have hh : ((As.map List.dropLast).flatten ++ B).head? = A.getLast? := by
      rcases As with _ | ⟨A', As⟩
      · have := (List.isChain_cons.mp hc).1 B (by simp)
        simpa using this
      · have h1 := (List.isChain_cons.mp hc).1 A' (by simp)
        have hA' : 2 ≤ A'.length := hne A' (by simp)
        simp only [List.map_cons, List.flatten_cons, List.append_assoc]
        rw [head?_dropLast_append hA']
        exact h1
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    rw [steps_dropLast_append hAne hh, ih]

variable {r : ℕ}

private theorem val_add_one' (i : Fin (r + 1)) :
    (i + 1).val = if i.val = r then 0 else i.val + 1 := by
  rw [Fin.val_add_one]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (by rw [h1]; simp) h2
  · exact absurd (Fin.ext (by simp [h2])) h1
  · rfl

/- By cancellation (`add_ne_left`), this is `1 ≠ 0` in `Fin (r + 1)` (`Fin.zero_ne_one'`). -/
theorem fin_add_one_ne (hr : 1 ≤ r) (i : Fin (r + 1)) : i + 1 ≠ i := by
  have : NeZero r := ⟨by omega⟩
  exact add_ne_left.mpr (Fin.zero_ne_one' (n := r)).symm

private theorem fin_succ_eq (k : ℕ) (hk : k + 1 < r + 1) :
    (⟨k + 1, hk⟩ : Fin (r + 1)) = (⟨k, by omega⟩ : Fin (r + 1)) + 1 := by
  ext; rw [val_add_one']; split_ifs <;> simp_all; omega

variable {r : ℕ}

/- A cyclic chain of arcs: each arc a grid path of at least two points, each arc ending where the
next one starts, consecutive arcs meeting only there, non-consecutive arcs disjoint. -/
structure ArcCycle (A : Fin (r + 1) → List (ℕ × ℕ)) : Prop where
  two : ∀ i, 2 ≤ (A i).length
  nodup : ∀ i, (A i).Nodup
  chain : ∀ i, (A i).IsChain GridAdj
  link : ∀ i, (A (i + 1)).head? = (A i).getLast?
  consec : ∀ i c, c ∈ A i → c ∈ A (i + 1) → (A i).getLast? = some c
  disj : ∀ i j, j ≠ i → j ≠ i + 1 → i ≠ j + 1 → ∀ c ∈ A i, c ∉ A j

/- The closed walk through a cyclic chain of arcs. -/
def arcLoop (A : Fin (r + 1) → List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((List.ofFn A).map List.dropLast).flatten

theorem csteps_arcLoop {A : Fin (r + 1) → List (ℕ × ℕ)} (h : ArcCycle A) :
    csteps (arcLoop A) = ((List.ofFn A).map steps).flatten := by
  have hsplit : List.ofFn A = (List.ofFn fun i : Fin r => A i.castSucc) ++ [A (Fin.last r)] := by
    rw [List.ofFn_succ', List.concat_eq_append]
  have hne : ∀ i, A i ≠ [] := fun i e => by have := h.two i; simp [e] at this
  obtain ⟨x0, hx0⟩ : ∃ x0, (A 0).head? = some x0 := by
    rcases hA : A 0 with _ | ⟨x, _⟩
    · exact absurd hA (hne 0)
    · exact ⟨x, rfl⟩
  have hlast : (A (Fin.last r)).dropLast ++ [x0] = A (Fin.last r) := by
    have e1 := List.dropLast_append_getLast (hne (Fin.last r))
    have e2 : (A (Fin.last r)).getLast (hne _) = x0 := by
      have := h.link (Fin.last r)
      simp only [Fin.last_add_one] at this
      rw [hx0, List.getLast?_eq_some_getLast (hne _)] at this
      exact (Option.some.inj this).symm
    rw [e2] at e1
    exact e1
  have htake : (arcLoop A).take 1 = [x0] := by
    unfold arcLoop
    rw [List.ofFn_succ, List.map_cons, List.flatten_cons, List.take_one,
      head?_dropLast_append (h.two 0), hx0]
    rfl
  have hch : (List.ofFn A).IsChain (fun X Y => Y.head? = X.getLast?) := by
    rw [List.isChain_iff_getElem]
    intro k hk
    simp only [List.length_ofFn] at hk
    simp only [List.getElem_ofFn]
    rw [fin_succ_eq k (by omega)]
    exact h.link _
  unfold csteps
  rw [htake]
  unfold arcLoop
  rw [hsplit, List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton,
    List.append_assoc, hlast]
  rw [steps_chain _ _ (fun X hX => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hX; exact h.two _)
    (hsplit ▸ hch)]
  simp

/- **A cyclic chain of at least three arcs closes into a simple loop.** -/
theorem simpleLoop_arcLoop (hr : 2 ≤ r) {A : Fin (r + 1) → List (ℕ × ℕ)} (h : ArcCycle A) :
    SimpleLoop (arcLoop A) := by
  have notLast : ∀ i c, (A i).getLast? = some c → c ∉ (A i).dropLast := fun i c hc =>
    not_mem_dropLast_of_last (h.nodup i) hc
  refine ⟨?_, ?_, ?_⟩
  · unfold arcLoop
    rw [List.length_flatten, List.map_map, List.map_ofFn, List.sum_ofFn]
    have : ∀ i, 1 ≤ ((List.length ∘ List.dropLast) ∘ A) i := fun i => by
      simp only [Function.comp_apply, List.length_dropLast]; have := h.two i; omega
    have := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) => this i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
    omega
  · unfold arcLoop
    rw [List.nodup_flatten, List.map_ofFn]
    refine ⟨fun L hL => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hL
      exact (h.nodup i).sublist (List.dropLast_sublist _)
    · rw [List.pairwise_ofFn]
      intro i j hij
      rw [List.disjoint_left]
      intro c hci hcj
      simp only [Function.comp_apply] at hci hcj
      have ci := List.dropLast_subset _ hci
      have cj := List.dropLast_subset _ hcj
      have hlt : i.val < j.val := hij
      by_cases c1 : j = i + 1
      · subst c1
        exact notLast i c (h.consec i c ci cj) hci
      · by_cases c2 : i = j + 1
        · subst c2
          exact notLast j c (h.consec j c cj ci) hcj
        · exact h.disj i j (fun e => by subst e; omega) c1 c2 c ci cj
  · intro e he
    rw [csteps_arcLoop h, List.mem_flatten] at he
    obtain ⟨L, hL, he⟩ := he
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hL
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hS
    exact forall_steps_of_isChain (h.chain i) e he

/- A path meeting two sets has a sub-path from one to the other whose inner points avoid both. -/
theorem exists_clean (P : List (ℕ × ℕ)) (S T : ℕ × ℕ → Prop) (hS : ∃ c ∈ P, S c)
    (hT : ∃ c ∈ P, T c) :
    ∃ i j, ∃ (hi : i < P.length) (hj : j < P.length), S P[i] ∧ T P[j] ∧
      ∀ m (hm : m < P.length), min i j < m → m < max i j → ¬S P[m] ∧ ¬T P[m] := by
  classical
  obtain ⟨c, hc, hcS⟩ := hS
  obtain ⟨d, hd, hdT⟩ := hT
  obtain ⟨i0, hi0, rfl⟩ := List.mem_iff_getElem.mp hc
  obtain ⟨j0, hj0, rfl⟩ := List.mem_iff_getElem.mp hd
  -- minimize the distance between an `S`-index and a `T`-index
  have hex : ∃ n, ∃ i j, ∃ (hi : i < P.length) (hj : j < P.length), S P[i] ∧ T P[j] ∧
      max i j - min i j = n := ⟨_, i0, j0, hi0, hj0, hcS, hdT, rfl⟩
  obtain ⟨i, j, hi, hj, hiS, hjT, hn⟩ := Nat.find_spec hex
  refine ⟨i, j, hi, hj, hiS, hjT, fun m hm h1 h2 => ⟨fun hmS => ?_, fun hmT => ?_⟩⟩
  · have := Nat.find_min' hex ⟨m, j, hm, hj, hmS, hjT, rfl⟩
    omega
  · have := Nat.find_min' hex ⟨i, m, hi, hm, hiS, hmT, rfl⟩
    omega

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
