/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ScheduleNotOutputBySafeLockingPolicyDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# SAT reduces to SCHEDULE NOT OUTPUT BY ANY SAFE LOCKING POLICY

This module proves `satDec_polyManyOneRed_scheduleNotOutputBySafeLockingPolicy`: SAT has a
polynomial-time many-one reduction to the problem of deciding whether no SSR-safe locking policy
produces a given schedule.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ScheduleNotOutputBySafeLockingPolicy

open MetaMathlibExt.Complexity.NPComplete.MultiversionSerializability hiding WellFormed
open MetaMathlibExt.Complexity.NPComplete.UnsafeLockingPolicy (IsSerializable)
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open GraphColoring.Hardness GraphColoring.Transducer
open Function (update update_self update_of_ne update_comm update_idem)

/-! ### Running a schedule -/

-- The current value of every entity.
private abbrev Store := ℕ → Value

-- The state of a run: the store, and for each transaction its number of steps and its reads.
private structure RunState where
  store : Store
  cnt : ℕ → ℕ
  args : ℕ → List Value

private def RunState.step (s : RunState) (a : ℕ × ℕ × Bool) : RunState where
  store := if a.2.2 then Function.update s.store a.2.1 (.app a.1 (s.cnt a.1) (s.args a.1))
    else s.store
  cnt := Function.update s.cnt a.1 (s.cnt a.1 + 1)
  args := if a.2.2 then s.args
    else Function.update s.args a.1 (s.args a.1 ++ [s.store a.2.1])

private def RunState.init : RunState := ⟨.init, fun _ => 0, fun _ => []⟩

private def run (S : Schedule) : RunState := S.foldl RunState.step RunState.init

private theorem run_snoc (S : Schedule) (a : ℕ × ℕ × Bool) : run (S ++ [a]) = (run S).step a := by
  simp [run]

private theorem action_append {S : Schedule} {p : ℕ} (hp : p < S.length) (T : Schedule) :
    action (S ++ T) p = action S p := by
  simp [action, List.getD_eq_getElem?_getD, List.getElem?_append_left hp]

private theorem action_snoc (S : Schedule) (a : ℕ × ℕ × Bool) : action (S ++ [a]) S.length = a := by
  simp [action, List.getD_eq_getElem?_getD]

private theorem standard_append {S : Schedule} {p : ℕ} (hp : p < S.length) (T : Schedule) :
    standard (S ++ T) p = standard S p := by
  unfold standard
  congr 1
  refine List.filter_congr fun q hq => ?_
  rw [List.mem_range] at hq
  rw [action_append hp, action_append (hq.trans hp)]

private theorem stepValue_append {S : Schedule} {vals : List Value} (h : vals.length < S.length)
    (T : Schedule) (a : ℕ × ℕ × Bool) :
    stepValue (S ++ T) (standard (S ++ T)) vals a = stepValue S (standard S) vals a := by
  unfold stepValue
  rw [standard_append h, List.take_append_of_le_length h.le]
  congr 3
  refine List.filter_congr fun q hq => ?_
  rw [List.mem_range] at hq
  rw [action_append (hq.trans h)]

private theorem values_snoc (S : Schedule) (a : ℕ × ℕ × Bool) :
    values (S ++ [a]) (standard (S ++ [a])) = values S (standard S) ++
      [stepValue (S ++ [a]) (standard (S ++ [a])) (values S (standard S)) a] ∧
      (values S (standard S)).length = S.length := by
  have key : ∀ (U : Schedule) (T R : Schedule), S = T ++ R → ∀ v : List Value, v = [] →
      (T.foldl (fun vals a => vals ++ [stepValue (S ++ U) (standard (S ++ U)) vals a]) v =
        T.foldl (fun vals a => vals ++ [stepValue S (standard S) vals a]) v) ∧
      (T.foldl (fun vals a => vals ++ [stepValue S (standard S) vals a]) v).length = T.length := by
    intro U T
    induction T using List.reverseRecOn with
    | nil => intro R _ v hv; simp [hv]
    | append_singleton T b ih =>
      intro R hR v hv
      obtain ⟨h₁, h₂⟩ := ih (b :: R) (by simp [hR]) v hv
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, h₁, h₂]
      refine ⟨?_, rfl⟩
      rw [stepValue_append]
      rw [h₂, hR]
      simp
  obtain ⟨h₁, h₂⟩ := key [a] S [] (by simp) [] rfl
  refine ⟨?_, h₂⟩
  unfold values
  rw [List.foldl_append, h₁]
  rfl

-- What a run computes: the store, the step counts and the values read so far.
private theorem run_spec (S : Schedule) :
    (∀ x, finalValue S (standard S) x = (run S).store x) ∧
    (∀ t, (S.filter fun b => b.1 == t).length = (run S).cnt t) ∧
    ∀ t, (((List.range S.length).filter fun q => (action S q).1 == t && !(action S q).2.2).map
      fun q => (values S (standard S)).getD q (.init 0)) = (run S).args t := by
  induction S using List.reverseRecOn with
  | nil => simp [finalValue, run, RunState.init]
  | append_singleton S a ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    obtain ⟨hv, hl⟩ := values_snoc S a
    have hr : ∀ x : ℕ, ((List.range S.length).filter fun q =>
        (action (S ++ [a]) q).2.2 && (action (S ++ [a]) q).2.1 == x) =
        (List.range S.length).filter fun q => (action S q).2.2 && (action S q).2.1 == x := by
      intro x
      refine List.filter_congr fun q hq => ?_
      rw [action_append (List.mem_range.1 hq)]
    have hf : ∀ t : ℕ, ((List.range S.length).filter fun q =>
        (action (S ++ [a]) q).1 == t && !(action (S ++ [a]) q).2.2) =
        (List.range S.length).filter fun q => (action S q).1 == t && !(action S q).2.2 := by
      intro t
      refine List.filter_congr fun q hq => ?_
      rw [action_append (List.mem_range.1 hq)]
    have hg : ∀ v w : Value, (values S (standard S) ++ [v]).getD S.length w = v := by
      intro v w
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hl.le, hl, Nat.sub_self]
      rfl
    have hs : stepValue (S ++ [a]) (standard (S ++ [a])) (values S (standard S)) a =
        if a.2.2 then .app a.1 ((run S).cnt a.1) ((run S).args a.1)
          else (run S).store a.2.1 := by
      unfold stepValue
      rw [hl, hf, h₃, List.take_left' rfl, h₂]
      split_ifs
      · rfl
      · rw [← h₁]
        have : standard (S ++ [a]) S.length = ((List.range S.length).filter fun q =>
            (action S q).2.2 && (action S q).2.1 == a.2.1).getLast? := by
          unfold standard
          rw [action_snoc, hr]
        rw [this]
        rfl
    refine ⟨fun x => ?_, fun t => ?_, fun t => ?_⟩
    · have hfin : finalValue (S ++ [a]) (standard (S ++ [a])) x =
          if a.2.2 && a.2.1 == x then
            stepValue (S ++ [a]) (standard (S ++ [a])) (values S (standard S)) a
          else finalValue S (standard S) x := by
        unfold finalValue
        rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append, hr, hv]
        by_cases hx : (a.2.2 && a.2.1 == x) = true
        · simp only [action_snoc, hx, List.filter_cons, List.filter_nil, ↓reduceIte,
            List.getLast?_concat]
          exact hg _ _
        · simp only [action_snoc, hx, List.filter_cons, List.filter_nil, Bool.false_eq_true,
            ↓reduceIte, List.append_nil]
          split
          · rfl
          · rename_i q hq
            have := List.mem_of_getLast? hq
            simp only [List.mem_filter, List.mem_range] at this
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hl ▸ this.1)]
      rw [hfin, hs, h₁, run_snoc]
      by_cases hw : a.2.2 = true
      · by_cases hx : a.2.1 = x
        · subst hx
          simp [RunState.step, hw]
        · simp [RunState.step, hw, hx, Function.update_of_ne (Ne.symm hx)]
      · simp [RunState.step, hw]
    · rw [List.filter_append, List.length_append, h₂, run_snoc]
      by_cases ht : a.1 = t
      · subst ht; simp [RunState.step]
      · simp [RunState.step, ht, Function.update_of_ne (Ne.symm ht)]
    · rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append, hf, hv,
        List.map_append, run_snoc]
      have hm : (((List.range S.length).filter fun q => (action S q).1 == t &&
          !(action S q).2.2).map fun q => (values S (standard S) ++
            [stepValue (S ++ [a]) (standard (S ++ [a])) (values S (standard S)) a]).getD q
              (.init 0)) = (run S).args t := by
        rw [← h₃]
        refine List.map_congr_left fun q hq => ?_
        simp only [List.mem_filter, List.mem_range] at hq
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hl ▸ hq.1)]
      rw [hm]
      by_cases hw : a.2.2 = true
      · simp [action_snoc, RunState.step, hw]
      · by_cases ht : a.1 = t
        · subst ht
          simp only [action_snoc, RunState.step, hw, hs, List.filter_cons, List.filter_nil,
            beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte, List.map_cons,
            List.map_nil, hg, Function.update_self, Bool.false_eq_true]
        · simp [action_snoc, RunState.step, hw, ht, Function.update_of_ne (Ne.symm ht)]

/-! ### Consecutive steps of one transaction -/

-- The store after the consecutive steps `T` of transaction `t`, the first of which has index `k`,
-- when `t` has read the values `r` before.
private def exec (t : ℕ) : ℕ → List Value → List Act → Store → Store
  | _, _, [], s => s
  | k, r, (x, true) :: T, s => exec t (k + 1) r T (update s x (.app t k r))
  | k, r, (x, false) :: T, s => exec t (k + 1) (r ++ [s x]) T s

private theorem foldl_step (t : ℕ) : ∀ (T : List Act) (s : RunState),
    ((T.map fun a => (t, a.1, a.2)).foldl RunState.step s).store =
      exec t (s.cnt t) (s.args t) T s.store ∧
    ∀ i ≠ t, ((T.map fun a => (t, a.1, a.2)).foldl RunState.step s).cnt i = s.cnt i ∧
      ((T.map fun a => (t, a.1, a.2)).foldl RunState.step s).args i = s.args i
  | [], s => ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | (x, w) :: T, s => by
    obtain ⟨h₁, h₂⟩ := foldl_step t T (s.step (t, x, w))
    refine ⟨?_, fun i hi => ?_⟩
    · rw [List.map_cons, List.foldl_cons, h₁]
      cases w <;> simp [exec, RunState.step]
    · rw [List.map_cons, List.foldl_cons, (h₂ i hi).1, (h₂ i hi).2]
      cases w <;> simp [RunState.step, update_of_ne hi]

private theorem exec_update {t x : ℕ} {v : Value} : ∀ {T : List Act} {k : ℕ} {r : List Value}
    {s : Store}, (∀ b, (x, b) ∉ T) → exec t k r T (update s x v) = update (exec t k r T s) x v
  | [], _, _, _, _ => rfl
  | (y, w) :: T, k, r, s, h => by
    have hy : y ≠ x := fun e => h w (by simp [e])
    have hT : ∀ b, (x, b) ∉ T := fun b hb => h b (List.mem_cons_of_mem _ hb)
    cases w
    · simp only [exec, update_of_ne hy]
      exact exec_update hT
    · simp only [exec]
      rw [update_comm hy.symm, exec_update hT]

private theorem exec_overwrite {t x : ℕ} {v : Value} : ∀ {T : List Act} {k : ℕ} {r : List Value}
    {s : Store}, (x, true) ∈ T → (x, false) ∉ T →
      exec t k r T (update s x v) = exec t k r T s
  | (y, w) :: T, k, r, s, h, h' => by
    have hT : (x, false) ∉ T := fun hb => h' (List.mem_cons_of_mem _ hb)
    cases w
    · have hy : y ≠ x := fun e => h' (by simp [e])
      simp only [exec, update_of_ne hy]
      exact exec_overwrite (by simpa using h) hT
    · simp only [exec]
      by_cases hy : y = x
      · rw [hy, update_idem]
      · rw [update_comm (Ne.symm hy)]
        exact exec_overwrite (by simpa [Ne.symm hy] using h) hT

private theorem exec_of_not_mem {t x : ℕ} : ∀ {T : List Act} {k : ℕ} {r : List Value} {s : Store},
    (x, true) ∉ T → exec t k r T s x = s x
  | [], _, _, _, _ => rfl
  | (y, w) :: T, k, r, s, h => by
    have hT : (x, true) ∉ T := fun hb => h (List.mem_cons_of_mem _ hb)
    cases w
    · exact exec_of_not_mem (T := T) hT
    · have hy : x ≠ y := fun e => h (by simp [e])
      simp only [exec]
      rw [exec_of_not_mem hT, update_of_ne hy]

private theorem exec_of_mem {t x : ℕ} : ∀ {T : List Act} {k : ℕ} {r : List Value} {s : Store},
    (x, true) ∈ T → ∃ i q, exec t k r T s x = .app t i q
  | (y, w) :: T, k, r, s, h => by
    by_cases hT : (x, true) ∈ T
    · cases w <;> exact exec_of_mem (T := T) hT
    · obtain ⟨rfl, rfl⟩ : x = y ∧ true = w := by simpa [hT] using h
      exact ⟨k, r, by simp only [exec]; rw [exec_of_not_mem hT, update_self]⟩

-- Two pieces of transactions without a common entity that one of them writes.
private def Apart (T T' : List Act) : Prop :=
  ∀ x, ((x, true) ∈ T → ∀ b, (x, b) ∉ T') ∧ ((x, true) ∈ T' → ∀ b, (x, b) ∉ T)

private theorem exec_comm {t t' k' : ℕ} {r' : List Value} {T' : List Act} :
    ∀ {T : List Act} {k : ℕ} {r : List Value} {s : Store}, Apart T T' →
      exec t k r T (exec t' k' r' T' s) = exec t' k' r' T' (exec t k r T s)
  | [], _, _, _, _ => rfl
  | (x, w) :: T, k, r, s, h => by
    have hT : Apart T T' := fun y =>
      ⟨fun hy => (h y).1 (List.mem_cons_of_mem _ hy),
        fun hy b hb => (h y).2 hy b (List.mem_cons_of_mem _ hb)⟩
    cases w
    · have hx : (x, true) ∉ T' := fun hx => (h x).2 hx false (by simp)
      simp only [exec, exec_of_not_mem hx]
      exact exec_comm hT
    · simp only [exec]
      rw [← exec_update ((h x).1 (by simp)), exec_comm hT]

/-! ### Transactions run one after another -/

-- The store after running the transactions of the list `l` one after another, `T j` being the
-- steps of transaction `j`.
private def sweep (T : ℕ → List Act) (l : List ℕ) (s : Store) : Store :=
  l.foldl (fun s j => exec j 0 [] (T j) s) s

private theorem sweep_cons (T : ℕ → List Act) (j : ℕ) (l : List ℕ) (s : Store) :
    sweep T (j :: l) s = sweep T l (exec j 0 [] (T j) s) := rfl

private theorem sweep_append (T : ℕ → List Act) (l l' : List ℕ) (s : Store) :
    sweep T (l ++ l') s = sweep T l' (sweep T l s) := by
  simp [sweep]

private theorem sweep_of_not_mem {T : ℕ → List Act} {x : ℕ} : ∀ {l : List ℕ} {s : Store},
    (∀ j ∈ l, (x, true) ∉ T j) → sweep T l s x = s x
  | [], _, _ => rfl
  | j :: l, s, h => by
    rw [sweep_cons, sweep_of_not_mem fun i hi => h i (List.mem_cons_of_mem _ hi),
      exec_of_not_mem (h j (by simp))]

private theorem sweep_of_mem {T : ℕ → List Act} {x : ℕ} : ∀ {l : List ℕ} {s : Store},
    (∃ j ∈ l, (x, true) ∈ T j) → ∃ t i q, sweep T l s x = .app t i q
  | j :: l, s, h => by
    rw [sweep_cons]
    by_cases hl : ∃ i ∈ l, (x, true) ∈ T i
    · exact sweep_of_mem hl
    · push Not at hl
      obtain ⟨i, hi, hx⟩ := h
      rw [sweep_of_not_mem hl]
      rcases List.mem_cons.1 hi with rfl | hi
      · exact ⟨_, exec_of_mem hx⟩
      · exact absurd hx (hl i hi)

private theorem sweep_overwrite {T : ℕ → List Act} {x : ℕ} {v : Value} : ∀ {l : List ℕ} {s : Store},
    (∃ j ∈ l, (x, true) ∈ T j) → (∀ j ∈ l, (x, false) ∉ T j) →
      sweep T l (update s x v) = sweep T l s
  | j :: l, s, h, h' => by
    rw [sweep_cons, sweep_cons]
    by_cases hj : (x, true) ∈ T j
    · rw [exec_overwrite hj (h' j (by simp))]
    · rw [exec_update (by rintro (_ | _); exacts [h' j (by simp), hj])]
      refine sweep_overwrite ?_ fun i hi => h' i (List.mem_cons_of_mem _ hi)
      obtain ⟨i, hi, hx⟩ := h
      rcases List.mem_cons.1 hi with rfl | hi
      · exact absurd hx hj
      · exact ⟨i, hi, hx⟩

private theorem sweep_update {T : ℕ → List Act} {x : ℕ} {v : Value} : ∀ {l : List ℕ} {s : Store},
    (∀ j ∈ l, ∀ b, (x, b) ∉ T j) → sweep T l (update s x v) = update (sweep T l s) x v
  | [], _, _ => rfl
  | j :: l, s, h => by
    rw [sweep_cons, sweep_cons, exec_update (h j (by simp)),
      sweep_update fun i hi => h i (List.mem_cons_of_mem _ hi)]

private theorem sweep_comm {T : ℕ → List Act} {j : ℕ} : ∀ {l : List ℕ} {s : Store},
    (∀ i ∈ l, Apart (T i) (T j)) →
      sweep T l (exec j 0 [] (T j) s) = exec j 0 [] (T j) (sweep T l s)
  | [], _, _ => rfl
  | i :: l, s, h => by
    rw [sweep_cons, sweep_cons, exec_comm (h i (by simp)),
      sweep_comm fun i hi => h i (List.mem_cons_of_mem _ hi)]

/-! ### The transactions of the reduction -/

-- Transaction `u` lies in layer `u / 4`. For `u % 4 = 0` it only writes entity `u`; the other three
-- transactions of a layer first write the entities `v ∈ K u`, then read the entities
-- `4 (u / 4)` and `4 (u / 4) + 4`, and then write entity `u`.
private def block (K : ℕ → List ℕ) (u : ℕ) : List Act :=
  (K u).map (fun v => (v, true)) ++
    ((if u % 4 = 0 then [] else [(4 * (u / 4), false), (4 * (u / 4) + 4, false)]) ++ [(u, true)])

private theorem mem_block_true {K : ℕ → List ℕ} {u x : ℕ} :
    (x, true) ∈ block K u ↔ x ∈ K u ∨ x = u := by
  unfold block
  split_ifs <;> simp

private theorem mem_block_false {K : ℕ → List ℕ} {u x : ℕ} :
    (x, false) ∈ block K u ↔ u % 4 ≠ 0 ∧ (x = 4 * (u / 4) ∨ x = 4 * (u / 4) + 4) := by
  unfold block
  split_ifs with h <;> simp [h]

-- The assumptions on `K`: `v ∈ K u` only for `v` in an earlier layer than `u`, neither `u` nor `v`
-- is a multiple of `4`, `K v` is empty for `v ∈ K u`, and the lists `K u` are disjoint and have no
-- repetitions.
private structure Kills (K : ℕ → List ℕ) : Prop where
  low : ∀ {u v}, v ∈ K u → v / 4 < u / 4
  node : ∀ {u v}, v ∈ K u → v % 4 ≠ 0
  sep : ∀ {u}, u % 4 = 0 → K u = []
  uniq : ∀ {u u' v}, v ∈ K u → v ∈ K u' → u = u'
  nodup : ∀ u, (K u).Nodup
  leaf : ∀ {u v}, v ∈ K u → K v = []

private theorem apart_block {K : ℕ → List ℕ} (hK : Kills K) {a b : ℕ} (h : a / 4 < b / 4)
    (h' : a % 4 = 0 ∨ a / 4 + 1 < b / 4) (hk : a ∉ K b) : Apart (block K b) (block K a) := by
  intro x
  constructor
  · intro hx w hw
    rw [mem_block_true] at hx
    cases w
    · rw [mem_block_false] at hw
      rcases hx with hx | rfl
      · have := hK.node hx
        omega
      · omega
    · rw [mem_block_true] at hw
      rcases hx with hx | rfl <;> rcases hw with hw | hw
      · have := hK.uniq hx hw
        omega
      · exact hk (hw ▸ hx)
      · have := hK.low hw
        omega
      · omega
  · intro hx w hw
    rw [mem_block_true] at hx
    cases w
    · rw [mem_block_false] at hw
      rcases hx with hx | rfl
      · have := hK.node hx
        omega
      · omega
    · rw [mem_block_true] at hw
      rcases hx with hx | rfl <;> rcases hw with hw | hw
      · have := hK.uniq hx hw
        omega
      · have := hK.low hx
        omega
      · exact hk hw
      · omega

/-! ### A serial order for the middle part of a schedule -/

section Middle

variable {K : ℕ → List ℕ} {u : ℕ → ℕ} {T : ℕ → List Act}

open Classical in
-- The transactions of `l` whose last write is not overwritten later in `l`.
private noncomputable def alive (K : ℕ → List ℕ) (u : ℕ → ℕ) : List ℕ → List ℕ
  | [] => []
  | j :: l => if ∃ i ∈ l, u j ∈ K (u i) then alive K u l else j :: alive K u l

open Classical in
-- The transactions of `l` whose last write is overwritten later in `l`.
private noncomputable def dead (K : ℕ → List ℕ) (u : ℕ → ℕ) : List ℕ → List ℕ
  | [] => []
  | j :: l => if ∃ i ∈ l, u j ∈ K (u i) then j :: dead K u l else dead K u l

private theorem alive_subset : ∀ {l : List ℕ}, alive K u l ⊆ l
  | [] => by simp [alive]
  | j :: l => by
    unfold alive
    split_ifs
    · exact fun i hi => List.mem_cons_of_mem _ (alive_subset hi)
    · exact List.cons_subset_cons _ alive_subset

private theorem dead_append_alive : ∀ l : List ℕ, (dead K u l ++ alive K u l).Perm l
  | [] => by simp [dead, alive]
  | j :: l => by
    unfold dead alive
    split_ifs
    · exact (dead_append_alive l).cons j
    · exact List.perm_middle.trans ((dead_append_alive l).cons j)

private theorem pairwise_alive : ∀ {l : List ℕ}, (l.map u).Nodup →
    (alive K u l).Pairwise fun a b => u a ≠ u b ∧ u a ∉ K (u b)
  | [], _ => by simp [alive]
  | j :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    unfold alive
    split_ifs with hj
    · exact pairwise_alive h.2
    · refine List.pairwise_cons.2 ⟨fun i hi => ⟨fun e => h.1 ?_, fun hk => hj ?_⟩,
        pairwise_alive h.2⟩
      · exact e ▸ List.mem_map_of_mem (alive_subset hi)
      · exact ⟨i, alive_subset hi, hk⟩

-- A transaction that overwrites another one is alive, since nothing overwrites its last write.
private theorem mem_alive (hK : Kills K) {v i : ℕ} (hv : v ∈ K (u i)) :
    ∀ {l : List ℕ}, i ∈ l → i ∈ alive K u l
  | j :: l, h => by
    unfold alive
    have hn : ∀ w, u i ∉ K w := fun w hw => by simp [hK.leaf hw] at hv
    split_ifs with hj
    · rcases List.mem_cons.1 h with rfl | h
      · obtain ⟨_, _, hj⟩ := hj
        exact absurd hj (hn _)
      · exact mem_alive hK hv h
    · rcases List.mem_cons.1 h with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (mem_alive hK hv h)

private theorem exists_of_mem_dead (hK : Kills K) {j : ℕ} : ∀ {l : List ℕ}, j ∈ dead K u l →
    ∃ i ∈ alive K u l, u j ∈ K (u i)
  | i :: l, h => by
    unfold dead at h
    have hs : ∀ v ∈ alive K u l, v ∈ alive K u (i :: l) := by
      intro v hv
      unfold alive
      split_ifs
      · exact hv
      · exact List.mem_cons_of_mem _ hv
    have key : (∃ v ∈ l, u j ∈ K (u v)) → ∃ v ∈ alive K u (i :: l), u j ∈ K (u v) :=
      fun ⟨v, hv, hk⟩ => ⟨v, hs _ (mem_alive hK hk hv), hk⟩
    split_ifs at h with hi
    · rcases List.mem_cons.1 h with rfl | h
      · exact key hi
      · obtain ⟨v, hv, hk⟩ := exists_of_mem_dead hK h
        exact key ⟨v, alive_subset hv, hk⟩
    · obtain ⟨v, hv, hk⟩ := exists_of_mem_dead hK h
      exact key ⟨v, alive_subset hv, hk⟩

-- A transaction that is overwritten changes only its own entity.
private theorem exec_leaf {j : ℕ} {v : ℕ} (hv : K v = []) (s : Store) :
    ∃ w, exec j 0 [] (block K v) s = update s v w := by
  unfold block
  rw [hv]
  split_ifs <;> exact ⟨_, rfl⟩

private theorem sweep_overwritten (hK : Kills K) {j : ℕ} {l : List ℕ}
    (hT : ∀ i ∈ l, T i = block K (u i)) (hj : T j = block K (u j))
    (h : ∃ i ∈ l, u j ∈ K (u i)) (s : Store) :
    sweep T l (exec j 0 [] (T j) s) = sweep T l s := by
  obtain ⟨i, hi, hk⟩ := h
  obtain ⟨w, hw⟩ := exec_leaf (j := j) (hK.leaf hk) s
  rw [hj, hw]
  refine sweep_overwrite ⟨i, hi, ?_⟩ fun a ha => ?_
  · rw [hT i hi, mem_block_true]
    exact .inl hk
  · rw [hT a ha, mem_block_false]
    have := hK.node hk
    omega

private theorem sweep_alive (hK : Kills K) : ∀ {l : List ℕ} (s : Store),
    (∀ i ∈ l, T i = block K (u i)) → sweep T (alive K u l) s = sweep T l s
  | [], _, _ => rfl
  | j :: l, s, hT => by
    have hl : ∀ i ∈ l, T i = block K (u i) := fun i hi => hT i (List.mem_cons_of_mem _ hi)
    unfold alive
    split_ifs with hj
    · rw [sweep_alive hK s hl, sweep_cons, sweep_overwritten hK hl (hT j (by simp)) hj]
    · rw [sweep_cons, sweep_cons, sweep_alive hK _ hl]

-- The level after transaction `v`, from level `m`: it grows when `v` reads in layer `m`.
private def next (m v : ℕ) : ℕ := if v % 4 ≠ 0 ∧ v / 4 = m then m + 1 else m

-- The transactions of `l` that lie in a layer at most the current level.
private def late (u : ℕ → ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | m, j :: l => if u j / 4 ≤ m then j :: late u (next m (u j)) l else late u m l

-- The transactions of `l` that lie in a layer above the current level.
private def early (u : ℕ → ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | m, j :: l => if u j / 4 ≤ m then early u (next m (u j)) l else j :: early u m l

private theorem le_next (m v : ℕ) : m ≤ next m v := by
  unfold next
  split_ifs <;> omega

private theorem early_append_late : ∀ (l : List ℕ) (m : ℕ), (early u m l ++ late u m l).Perm l
  | [], _ => by simp [early, late]
  | j :: l, m => by
    unfold early late
    split_ifs
    · exact List.perm_middle.trans ((early_append_late l _).cons j)
    · exact (early_append_late l _).cons j

private theorem lt_of_mem_early {i : ℕ} : ∀ {l : List ℕ} {m : ℕ},
    i ∈ early u m l → i ∈ l ∧ m < u i / 4
  | j :: l, m, h => by
    unfold early at h
    split_ifs at h with hj
    · obtain ⟨h₁, h₂⟩ := lt_of_mem_early h
      exact ⟨List.mem_cons_of_mem _ h₁, (le_next _ _).trans_lt h₂⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨by simp, by omega⟩
      · obtain ⟨h₁, h₂⟩ := lt_of_mem_early h
        exact ⟨List.mem_cons_of_mem _ h₁, h₂⟩

private theorem mem_of_mem_late {i : ℕ} {l : List ℕ} {m : ℕ} (h : i ∈ late u m l) : i ∈ l :=
  (early_append_late l m).subset (List.mem_append_right _ h)

private theorem sweep_split (hK : Kills K) : ∀ {l : List ℕ} (m : ℕ) (s : Store),
    (∀ i ∈ l, T i = block K (u i)) → l.Pairwise (fun a b => u a ≠ u b ∧ u a ∉ K (u b)) →
      sweep T (early u m l ++ late u m l) s = sweep T l s
  | [], _, _, _, _ => rfl
  | j :: l, m, s, hT, hp => by
    have hl : ∀ i ∈ l, T i = block K (u i) := fun i hi => hT i (List.mem_cons_of_mem _ hi)
    obtain ⟨hj, hp⟩ := List.pairwise_cons.1 hp
    unfold early late
    split_ifs with h
    · rw [sweep_append, sweep_cons, ← sweep_comm, ← sweep_append, sweep_split hK _ _ hl hp,
        sweep_cons]
      intro i hi
      obtain ⟨hi, hm⟩ := lt_of_mem_early hi
      rw [hT j (by simp), hl i hi]
      unfold next at hm
      refine apart_block hK ?_ ?_ (hj i hi).2 <;> split_ifs at hm <;> omega
    · rw [List.cons_append, sweep_cons, sweep_cons, sweep_split hK _ _ hl hp]

-- A late transaction that reads comes after transactions reading in all layers from the starting
-- level up to its own, none of which overwrites an earlier one.
private theorem exists_chain (hK : Kills K) {j : ℕ} (hj : u j % 4 ≠ 0) : ∀ {l : List ℕ} {m : ℕ},
    l.Pairwise (fun a b => u a ≠ u b ∧ u a ∉ K (u b)) → j ∈ late u m l → m ≤ u j / 4 →
      ∃ f : ℕ → ℕ, (∀ ℓ, m ≤ ℓ → ℓ ≤ u j / 4 → f ℓ ∈ l ∧ u (f ℓ) % 4 ≠ 0 ∧ u (f ℓ) / 4 = ℓ) ∧
        ∀ ℓ ℓ', m ≤ ℓ → ℓ < ℓ' → ℓ' ≤ u j / 4 → u (f ℓ) ∉ K (u (f ℓ'))
  | i :: l, m, hp, h, hm => by
    obtain ⟨hi, hp⟩ := List.pairwise_cons.1 hp
    by_cases hjm : u j / 4 = m
    · exact ⟨fun _ => j, fun ℓ h₁ h₂ => ⟨mem_of_mem_late h, hj, show u j / 4 = ℓ by omega⟩,
        fun ℓ ℓ' h₁ h₂ h₃ => by omega⟩
    have weak : ∀ {m'}, m' = m → j ∈ late u m' l → ∃ f : ℕ → ℕ, (∀ ℓ, m ≤ ℓ → ℓ ≤ u j / 4 →
        f ℓ ∈ i :: l ∧ u (f ℓ) % 4 ≠ 0 ∧ u (f ℓ) / 4 = ℓ) ∧
          ∀ ℓ ℓ', m ≤ ℓ → ℓ < ℓ' → ℓ' ≤ u j / 4 → u (f ℓ) ∉ K (u (f ℓ')) := by
      rintro m' rfl h
      obtain ⟨f, h₁, h₂⟩ := exists_chain hK hj hp h hm
      exact ⟨f, fun ℓ a b => ⟨List.mem_cons_of_mem _ (h₁ ℓ a b).1, (h₁ ℓ a b).2⟩, h₂⟩
    unfold late at h
    split_ifs at h with him
    · rcases List.mem_cons.1 h with rfl | h
      · omega
      · unfold next at h
        split_ifs at h with hn
        · obtain ⟨f, h₁, h₂⟩ := exists_chain hK hj hp h (by omega)
          refine ⟨update f m i, fun ℓ a b => ?_, fun ℓ ℓ' a b c => ?_⟩
          · by_cases hℓ : ℓ = m
            · subst hℓ
              rw [update_self]
              exact ⟨by simp, hn.1, hn.2⟩
            · rw [update_of_ne hℓ]
              have := h₁ ℓ (by omega) b
              exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
          · rw [update_of_ne (show ℓ' ≠ m by omega)]
            by_cases hℓ : ℓ = m
            · subst hℓ
              rw [update_self]
              exact (hi _ (h₁ ℓ' (by omega) c).1).2
            · rw [update_of_ne hℓ]
              exact h₂ ℓ ℓ' (by omega) b c
        · exact weak rfl h
    · exact weak rfl h

-- Let transaction `j₀` write entity `0` before the transactions of `b` and entity `4 L` after
-- them. If no choice of one reading transaction in each layer avoids `K`, then some serial order
-- of all these transactions leaves the same store.
private theorem exists_serial_middle (hK : Kills K) {L : ℕ} {b : List ℕ} {j₀ : ℕ}
    (hT : ∀ i ∈ b, T i = block K (u i)) (h₀ : T j₀ = [(0, true), (4 * L, true)])
    (hb : (b.map u).Nodup) (hu : ∀ i ∈ b, 0 < u i ∧ u i < 4 * L)
    (hf : ¬ ∃ f : ℕ → ℕ, (∀ ℓ < L, f ℓ % 4 ≠ 0 ∧ f ℓ / 4 = ℓ) ∧
      ∀ ℓ < L, ∀ ℓ' < L, f ℓ ∉ K (f ℓ')) :
    ∃ π : List ℕ, π.Perm (j₀ :: b) ∧ ∀ s : Store,
      update (sweep T b (update s 0 (.app j₀ 0 []))) (4 * L) (.app j₀ 1 []) = sweep T π s := by
  set l := alive K u b
  have hl : ∀ i ∈ l, i ∈ b := fun i hi => alive_subset hi
  have hp := pairwise_alive (K := K) hb
  refine ⟨dead K u b ++ (early u 0 l ++ j₀ :: late u 0 l), ?_, fun s => ?_⟩
  · refine (List.Perm.append_left _ (List.perm_middle.trans
      ((early_append_late l 0).cons j₀))).trans ?_
    exact List.perm_middle.trans ((dead_append_alive b).cons j₀)
  · have hd : ∀ (d : List ℕ) (s : Store), d ⊆ dead K u b →
        sweep T (early u 0 l ++ j₀ :: late u 0 l) (sweep T d s) =
          sweep T (early u 0 l ++ j₀ :: late u 0 l) s := by
      intro d
      induction d with
      | nil => exact fun _ _ => rfl
      | cons j d ih =>
        intro s hs
        rw [sweep_cons, ih _ fun i hi => hs (List.mem_cons_of_mem _ hi)]
        have hj : j ∈ dead K u b := hs (by simp)
        have hjb : j ∈ b := (dead_append_alive b).subset (List.mem_append_left _ hj)
        obtain ⟨i, hi, hk⟩ := exists_of_mem_dead hK hj
        obtain ⟨w, hw⟩ := exec_leaf (j := j) (hK.leaf hk) s
        rw [hT j hjb, hw]
        have hn := hK.node hk
        have hu' := hu j hjb
        refine sweep_overwrite ⟨i, ?_, ?_⟩ fun a ha => ?_
        · have := (early_append_late (u := u) l 0).symm.subset hi
          simp only [List.mem_append, List.mem_cons] at this ⊢
          tauto
        · rw [hT i (hl i hi), mem_block_true]
          exact .inl hk
        · have ha' : a = j₀ ∨ a ∈ l := by
            have := (early_append_late (u := u) l 0).subset (a := a)
            simp only [List.mem_append, List.mem_cons] at this ha
            tauto
          rcases ha' with rfl | ha'
          · simp [h₀]
          · rw [hT a (hl a ha'), mem_block_false]
            omega
    have hTl : ∀ i ∈ l, T i = block K (u i) := fun i hi => hT i (hl i hi)
    rw [sweep_append, hd _ _ (List.Subset.refl _), ← sweep_alive hK _ hT,
      ← sweep_split hK 0 _ hTl hp, sweep_append, sweep_append, sweep_cons, h₀]
    simp only [exec]
    rw [sweep_update (l := early u 0 l), sweep_update (l := late u 0 l) (x := 4 * L)]
    · intro i hi w hw
      have hib := mem_of_mem_late hi
      have hu' := hu i (hl i hib)
      rw [hTl i hib] at hw
      cases w
      · rw [mem_block_false] at hw
        obtain ⟨f, h₁, h₂⟩ := exists_chain hK hw.1 hp hi (Nat.zero_le _)
        refine hf ⟨fun ℓ => u (f ℓ), fun ℓ hℓ => (h₁ ℓ (Nat.zero_le _) (by omega)).2,
          fun ℓ hℓ ℓ' hℓ' hk => ?_⟩
        have e₁ := (h₁ ℓ (Nat.zero_le _) (by omega)).2.2
        have e₂ := (h₁ ℓ' (Nat.zero_le _) (by omega)).2.2
        have : u (f ℓ) / 4 < u (f ℓ') / 4 := hK.low hk
        exact h₂ ℓ ℓ' (Nat.zero_le _) (by omega) (by omega) hk
      · rw [mem_block_true] at hw
        rcases hw with hw | hw
        · have := hK.node hw
          omega
        · omega
    · intro i hi w hw
      obtain ⟨hi, hm⟩ := lt_of_mem_early hi
      rw [hTl i hi] at hw
      cases w
      · rw [mem_block_false] at hw
        omega
      · rw [mem_block_true] at hw
        rcases hw with hw | hw
        · have := hK.node hw
          omega
        · omega

end Middle

/-! ### Legal schedules, transaction by transaction -/

section Legal

variable {LV M : Type}

-- What a step of transaction `t` adds to the schedule without the locks.
private def visible (t : ℕ) : Option (LockedStep LV M) → Option (ℕ × ℕ × Bool)
  | some (.act a) => some (t, a.1, a.2)
  | _ => none

-- `deleteLocks`, with the locked transactions given by a function.
private def strip (R : ℕ → List (LockedStep LV M)) (σ : List ℕ) : Schedule :=
  (List.range σ.length).filterMap fun p =>
    visible (σ.getD p 0) (R (σ.getD p 0))[(σ.take p).count (σ.getD p 0)]?

private theorem deleteLocks_eq (Ls : List (List (LockedStep LV M))) (σ : List ℕ) :
    deleteLocks Ls σ = strip (fun t => Ls.getD t []) σ := by
  unfold deleteLocks strip visible
  rfl

-- `IsLegal`, with the locked transactions given by a function.
private def LegalFor (compat : M → M → Prop) (R : ℕ → List (LockedStep LV M)) (σ : List ℕ) : Prop :=
  (∀ t, σ.count t = (R t).length) ∧
    ∀ p ≤ σ.length, ∀ t t', t ≠ t' → ∀ v m m',
      HoldsAt (R t) ((σ.take p).count t) v m →
        HoldsAt (R t') ((σ.take p).count t') v m' → compat m m'

private theorem count_flatMap_replicate (g : ℕ → ℕ) (n t : ℕ) :
    ((List.range n).flatMap fun t => List.replicate (g t) t).count t =
      if t < n then g t else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.count_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_replicate]
    by_cases h : n = t
    · simp [h]
    · simp only [beq_iff_eq, h, ↓reduceIte]
      split_ifs <;> omega

private theorem isInterleaving_iff {lens σ : List ℕ} :
    IsInterleaving lens σ ↔ ∀ t, σ.count t = lens.getD t 0 := by
  unfold IsInterleaving
  rw [List.perm_iff_count]
  refine forall_congr' fun t => ?_
  rw [count_flatMap_replicate]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (by omega)]

private theorem isLegal_iff {compat : M → M → Prop} {Ls : List (List (LockedStep LV M))}
    {σ : List ℕ} : IsLegal compat Ls σ ↔ LegalFor compat (fun t => Ls.getD t []) σ := by
  unfold IsLegal LegalFor
  rw [isInterleaving_iff]
  refine and_congr_left' (forall_congr' fun t => ?_)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases Ls[t]? <;> rfl

private theorem strip_cons (R : ℕ → List (LockedStep LV M)) (t : ℕ) (σ : List ℕ) :
    strip R (t :: σ) = (visible t (R t)[0]?).toList ++ strip (update R t (R t).tail) σ := by
  unfold strip
  rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
  have h : ((fun p => visible ((t :: σ).getD p 0) (R ((t :: σ).getD p 0))[((t :: σ).take p).count
      ((t :: σ).getD p 0)]?) ∘ Nat.succ) = fun p => visible (σ.getD p 0)
        (update R t (R t).tail (σ.getD p 0))[(σ.take p).count (σ.getD p 0)]? := by
    funext p
    simp only [Function.comp_apply, Nat.succ_eq_add_one, List.getD_cons_succ, List.take_succ_cons,
      List.count_cons]
    by_cases ht : t = σ.getD p 0
    · rw [← ht]
      simp
    · rw [update_of_ne (Ne.symm ht), beq_eq_false_iff_ne.2 ht]
      simp
  rw [h]
  simp only [List.getD_cons_zero, List.take_zero, List.count_nil]
  cases visible t (R t)[0]? <;> rfl

private theorem strip_replicate (t : ℕ) (σ : List ℕ) : ∀ (T : List (LockedStep LV M))
    (R : ℕ → List (LockedStep LV M)) (Q : List (LockedStep LV M)), R t = T ++ Q →
      strip R (List.replicate T.length t ++ σ) =
        (actions T).map (fun a => (t, a.1, a.2)) ++ strip (update R t Q) σ
  | [], R, Q, h => by
    rw [List.nil_append] at h
    simp [actions, ← h]
  | s :: T, R, Q, h => by
    rw [List.length_cons, List.replicate_succ, List.cons_append, strip_cons,
      strip_replicate t σ T _ Q (by simp [h]), update_idem, ← List.append_assoc]
    congr 1
    cases s <;> simp [h, actions, visible]

end Legal

/-! ### One exclusive lock -/

-- One critical section: the steps `T` between locking and unlocking the only lock.
private def critical (T : List Act) : List (LockedStep Unit Unit) :=
  .lock () () :: (T.map .act ++ [.unlock () ()])

-- A transaction all of whose steps lie in the critical sections `X`, in this order.
private def lockAll (X : List (List Act)) : List (LockedStep Unit Unit) := X.flatMap critical

-- The schedule of consecutive pieces of transactions: a pair `(t, T)` is the steps `T` of `t`.
private def flat (Q : List (ℕ × List Act)) : Schedule :=
  Q.flatMap fun q => q.2.map fun a => (q.1, a.1, a.2)

private theorem actions_append {LV M : Type} (L L' : List (LockedStep LV M)) :
    actions (L ++ L') = actions L ++ actions L' := by
  simp [actions]

private theorem actions_critical (T : List Act) : actions (critical T) = T := by
  simp [actions, critical, List.filterMap_append, List.filterMap_map]

private theorem actions_lockAll (X : List (List Act)) : actions (lockAll X) = X.flatten := by
  induction X with
  | nil => rfl
  | cons T X ih =>
    rw [lockAll, List.flatMap_cons, actions_append, actions_critical, List.flatten_cons, ← ih]
    rfl

private theorem length_critical (T : List Act) : (critical T).length = T.length + 2 := by
  simp [critical]

private theorem getElem?_critical {T : List Act} {l : ℕ} (h : l < T.length) :
    (critical T)[l + 1]? = some (.act T[l]) := by
  simp [critical, List.getElem?_append_left, h]

-- A transaction holds the lock from the locking step to the unlocking step of a section.
private theorem holdsAt_critical {T : List Act} {X : List (List Act)} {i : ℕ} (h : 0 < i)
    (hi : i < T.length + 2) : HoldsAt (lockAll (T :: X)) i () () := by
  refine ⟨0, h, rfl, fun l hl hli => ?_⟩
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  rw [lockAll, List.flatMap_cons, List.getElem?_append_left (by rw [length_critical]; omega),
    Nat.succ_eq_add_one, getElem?_critical (by omega)]
  simp

private theorem holdsAt_append {LV M : Type} {L L' : List (LockedStep LV M)} {k : ℕ} {v : LV}
    {m : M} (h : HoldsAt L' k v m) : HoldsAt (L ++ L') (L.length + k) v m := by
  obtain ⟨i, hi, h₁, h₂⟩ := h
  refine ⟨L.length + i, by omega, ?_, fun l hl hlk => ?_⟩
  · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, h₁]
  · rw [List.getElem?_append_right (by omega)]
    exact h₂ _ (by omega) (by omega)

-- Under one exclusive lock, a legal schedule runs the critical sections one after another.
private theorem exists_sections : ∀ (n : ℕ) (σ : List ℕ) (X : ℕ → List (List Act)), σ.length ≤ n →
    LegalFor (fun _ _ => False) (fun t => lockAll (X t)) σ →
      ∃ Q : List (ℕ × List Act), strip (fun t => lockAll (X t)) σ = flat Q ∧
        ∀ t, (Q.filter fun q => q.1 == t).map Prod.snd = X t := by
  intro n
  induction n with
  | zero =>
    intro σ X hσ h
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hσ)
    refine ⟨[], rfl, fun t => ?_⟩
    have := h.1 t
    cases hX : X t with
    | nil => rfl
    | cons T Y => simp [hX, lockAll, critical] at this
  | succ n ih =>
    intro σ X hσ h
    match σ, h with
    | [], h => exact ih [] X (by simp) h
    | t :: σ, h =>
      have hne : ∀ a, 0 < (t :: σ).count a → ∃ T Y, X a = T :: Y := by
        intro a ha
        rw [h.1 a] at ha
        cases hX : X a with
        | nil => simp [hX, lockAll] at ha
        | cons T Y => exact ⟨T, Y, rfl⟩
      obtain ⟨T, Y, hX⟩ := hne t (by simp)
      have hlen : (lockAll (X t)).length = T.length + 2 + (lockAll Y).length := by
        rw [hX, lockAll, List.flatMap_cons, List.length_append, length_critical]
        rfl
      -- the steps up to the first unlocking step all belong to `t`
      have key : ∀ i ≤ T.length + 2, (t :: σ).take i = List.replicate i t := by
        intro i
        induction i with
        | zero => simp
        | succ i ihi =>
          intro hi
          have hi' := ihi (by omega)
          have hlt : i < (t :: σ).length := by
            by_contra hcon
            have h₁ := h.1 t
            rw [← List.take_of_length_le (Nat.le_of_not_lt hcon), hi', hlen,
              List.count_replicate_self] at h₁
            omega
          rw [List.take_succ_eq_append_getElem hlt, hi', List.replicate_succ']
          congr 2
          by_contra ha
          rcases Nat.eq_zero_or_pos i with rfl | hi0
          · simp at ha
          set a := (t :: σ)[i]
          obtain ⟨T', Y', hX'⟩ := hne a (List.count_pos_iff.2 (List.getElem_mem hlt))
          refine h.2 (i + 1) hlt a t ha () () () ?_ ?_
          · rw [List.take_succ_eq_append_getElem hlt, hi', List.count_append,
              List.count_replicate]
            change HoldsAt (lockAll (X a)) ((if t == a then i else 0) + [a].count a) () ()
            rw [ite_eq_right (by simpa using Ne.symm ha), List.count_singleton_self, hX']
            exact holdsAt_critical (by omega) (by omega)
          · rw [List.take_succ_eq_append_getElem hlt, hi', List.count_append,
              List.count_replicate_self]
            change HoldsAt (lockAll (X t)) (i + [a].count t) () ()
            rw [List.count_singleton, ite_eq_right (by simpa using ha), hX]
            exact holdsAt_critical (by omega) (by omega)
      set m := T.length + 2
      set τ := (t :: σ).drop m
      have hsplit : t :: σ = List.replicate m t ++ τ := by
        rw [← key m le_rfl, List.take_append_drop]
      have hR : (fun a => lockAll (update X t Y a)) =
          update (fun a => lockAll (X a)) t (lockAll Y) := by
        funext a
        by_cases ha : a = t
        · subst ha; simp
        · simp [update_of_ne ha]
      have hmle : m ≤ (t :: σ).length := by
        have h₁ := congrArg List.length hsplit
        rw [List.length_append, List.length_replicate] at h₁
        omega
      obtain ⟨Q, hQ, hQX⟩ := ih τ (update X t Y) (by
        have h₁ := congrArg List.length hsplit
        rw [List.length_append, List.length_replicate] at h₁
        omega) (by
        rw [hR]
        constructor
        · intro a
          have h₁ : (t :: σ).count a = (lockAll (X a)).length := h.1 a
          rw [hsplit, List.count_append, List.count_replicate] at h₁
          by_cases ha : a = t
          · subst ha
            rw [ite_eq_left (by simp)] at h₁
            rw [update_self]
            omega
          · rw [ite_eq_right (by simpa using Ne.symm ha)] at h₁
            rw [update_of_ne ha]
            omega
        · intro p hp a a' haa v w w' h₁ h₂
          have shift : ∀ {b}, HoldsAt (update (fun a => lockAll (X a)) t (lockAll Y) b)
              ((τ.take p).count b) v w →
                HoldsAt (lockAll (X b)) (((t :: σ).take (m + p)).count b) v w := by
            intro b hb
            have e : (t :: σ).take (m + p) = List.replicate m t ++ τ.take p := by
              rw [hsplit, List.take_append, List.length_replicate, List.take_of_length_le (by simp),
                Nat.add_sub_cancel_left]
            rw [e, List.count_append, List.count_replicate]
            by_cases hbt : b = t
            · subst hbt
              rw [update_self] at hb
              rw [ite_eq_left (by simp), hX,
                show m = (critical T).length from (length_critical T).symm]
              exact holdsAt_append hb
            · rw [update_of_ne hbt] at hb
              rw [ite_eq_right (by simpa using Ne.symm hbt), Nat.zero_add]
              exact hb
          refine h.2 (m + p) ?_ a a' haa v w w' (shift h₁) (shift h₂)
          have h₃ := congrArg List.length hsplit
          rw [List.length_append, List.length_replicate] at h₃
          omega)
      refine ⟨(t, T) :: Q, ?_, fun a => ?_⟩
      · rw [hR] at hQ
        rw [hsplit, show m = (critical T).length from (length_critical T).symm,
          strip_replicate t τ (critical T) _ (lockAll Y) (by rw [hX]; rfl), hQ, actions_critical]
        rfl
      · by_cases ha : a = t
        · subst ha
          simp [hQX, hX]
        · simp [hQX, Ne.symm ha, update_of_ne ha]

/-! ### Well-formed locked transactions and their schedules -/

section HoldsAt

variable {LV M : Type} {L L' : List (LockedStep LV M)} {v : LV} {m : M}

private theorem holdsAt_append_left {k : ℕ} (hk : k ≤ L.length) :
    HoldsAt (L ++ L') k v m ↔ HoldsAt L k v m := by
  unfold HoldsAt
  refine exists_congr fun i => and_congr_right fun hi => and_congr ?_ ?_
  · rw [List.getElem?_append_left (by omega)]
  · refine forall_congr' fun l => forall_congr' fun _ => forall_congr' fun hl => ?_
    rw [List.getElem?_append_left (by omega)]

private theorem holdsAt_append_right (h : ¬ HoldsAt L L.length v m) {k : ℕ} :
    HoldsAt (L ++ L') (L.length + k) v m ↔ HoldsAt L' k v m := by
  refine ⟨fun ⟨i, hi, h₁, h₂⟩ => ?_, holdsAt_append⟩
  rcases Nat.lt_or_ge i L.length with hi' | hi'
  · refine absurd ⟨i, hi', ?_, fun l hl hl' => ?_⟩ h
    · rwa [List.getElem?_append_left hi'] at h₁
    · have := h₂ l hl (by omega)
      rwa [List.getElem?_append_left hl'] at this
  · refine ⟨i - L.length, by omega, ?_, fun l hl hl' => ?_⟩
    · rwa [List.getElem?_append_right hi'] at h₁
    · have := h₂ (L.length + l) (by omega) (by omega)
      rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at this

private theorem LockedWF.append (h : LockedWF L) (h' : LockedWF L') : LockedWF (L ++ L') := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨h₁', h₂', h₃'⟩ := h'
  refine ⟨fun j v m hj => ?_, fun j v m hj => ?_, fun v m => ?_⟩
  · rcases Nat.lt_or_ge j L.length with hl | hl
    · rw [List.getElem?_append_left hl] at hj
      exact (holdsAt_append_left hl.le).2 (h₁ j v m hj)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
      rw [List.getElem?_append_right hl, Nat.add_sub_cancel_left] at hj
      exact holdsAt_append (h₁' k v m hj)
  · rcases Nat.lt_or_ge j L.length with hl | hl
    · rw [List.getElem?_append_left hl] at hj
      exact fun hh => h₂ j v m hj ((holdsAt_append_left hl.le).1 hh)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
      rw [List.getElem?_append_right hl, Nat.add_sub_cancel_left] at hj
      exact fun hh => h₂' k v m hj ((holdsAt_append_right (h₃ v m)).1 hh)
  · rw [List.length_append, holdsAt_append_right (h₃ v m)]
    exact h₃' v m

end HoldsAt

private theorem lockedWF_critical (T : List Act) : LockedWF (critical T) := by
  have hlast : (critical T)[T.length + 1]? = some (.unlock () ()) := by
    simp [critical]
  have hcase : ∀ j s, (critical T)[j]? = some s → j = 0 ∧ s = .lock () () ∨
      (∃ a, s = .act a) ∨ j = T.length + 1 ∧ s = .unlock () () := by
    intro j s hj
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · left
      simpa [critical, eq_comm] using hj
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      rcases Nat.lt_trichotomy j T.length with h | rfl | h
      · rw [Nat.succ_eq_add_one, getElem?_critical h] at hj
        exact .inr (.inl ⟨_, (Option.some.inj hj).symm⟩)
      · rw [Nat.succ_eq_add_one, hlast] at hj
        exact .inr (.inr ⟨rfl, (Option.some.inj hj).symm⟩)
      · rw [List.getElem?_eq_none (by rw [length_critical]; omega)] at hj
        simp at hj
  refine ⟨fun j v m hj => ?_, fun j v m hj => ?_, fun v m => ?_⟩
  · rcases hcase j _ hj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, -⟩
    · cases h
    · cases h
    · have := holdsAt_critical (T := T) (X := []) (i := T.length + 1) (by omega) (by omega)
      simpa [lockAll] using this
  · rcases hcase j _ hj with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨rfl, h⟩
    · rintro ⟨i, hi, -⟩
      omega
    · cases h
    · cases h
  · rintro ⟨i, hi, h₁, h₂⟩
    rcases hcase i _ h₁ with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨rfl, h⟩
    · exact h₂ _ (by omega) (by rw [length_critical]; omega) hlast
    · cases h
    · cases h

private theorem lockedWF_lockAll (X : List (List Act)) : LockedWF (lockAll X) := by
  induction X with
  | nil =>
    refine ⟨fun j v m hj => by simp [lockAll] at hj, fun j v m hj => by simp [lockAll] at hj, ?_⟩
    rintro v m ⟨i, hi, -⟩
    simp [lockAll] at hi
  | cons T X ih => exact (lockedWF_critical T).append ih

-- The critical sections of transaction `t` in `Q`, in order.
private def secsOf (Q : List (ℕ × List Act)) (t : ℕ) : List (List Act) :=
  (Q.filter fun q => q.1 == t).map Prod.snd

private theorem secsOf_cons (q : ℕ × List Act) (Q : List (ℕ × List Act)) (t : ℕ) :
    secsOf (q :: Q) t = if q.1 = t then q.2 :: secsOf Q t else secsOf Q t := by
  unfold secsOf
  by_cases h : q.1 = t <;> simp [h]

-- Every sequence of critical sections comes from a legal schedule under one exclusive lock.
private theorem exists_legal : ∀ Q : List (ℕ × List Act), ∃ σ : List ℕ,
    LegalFor (fun _ _ => False) (fun t => lockAll (secsOf Q t)) σ ∧
      strip (fun t => lockAll (secsOf Q t)) σ = flat Q
  | [] => by
    refine ⟨[], ⟨fun t => rfl, ?_⟩, rfl⟩
    rintro p hp t t' - v m m' ⟨i, hi, -⟩
    simp at hi
  | (t, T) :: Q => by
    obtain ⟨σ, ⟨h₁, h₂⟩, h₃⟩ := exists_legal Q
    have hR : (fun a => lockAll (secsOf Q a)) =
        update (fun a => lockAll (secsOf ((t, T) :: Q) a)) t (lockAll (secsOf Q t)) := by
      funext a
      by_cases ha : a = t
      · subst ha; simp
      · rw [update_of_ne ha, secsOf_cons, ite_eq_right (Ne.symm ha)]
    have ht : lockAll (secsOf ((t, T) :: Q) t) = critical T ++ lockAll (secsOf Q t) := by
      rw [secsOf_cons, ite_eq_left rfl]
      rfl
    have hne : ∀ {a}, a ≠ t → lockAll (secsOf ((t, T) :: Q) a) = lockAll (secsOf Q a) := by
      intro a ha
      rw [secsOf_cons, ite_eq_right (Ne.symm ha)]
    refine ⟨List.replicate (critical T).length t ++ σ, ⟨fun a => ?_, ?_⟩, ?_⟩
    · rw [List.count_append, List.count_replicate, h₁]
      by_cases ha : a = t
      · subst ha
        simp [ht]
      · simp [hne ha, Ne.symm ha]
    · intro p hp a a' haa v m m'
      rcases Nat.le_total p (critical T).length with hpl | hpl
      · have e : (List.replicate (critical T).length t ++ σ).take p = List.replicate p t := by
          rw [List.take_append_of_le_length (by simpa using hpl), List.take_replicate,
            Nat.min_eq_left hpl]
        have hz : ∀ {b}, b ≠ t → ∀ w, ¬ HoldsAt (lockAll (secsOf ((t, T) :: Q) b))
            (((List.replicate (critical T).length t ++ σ).take p).count b) v w := by
          rintro b hb w ⟨i, hi, -⟩
          rw [e, List.count_replicate, ite_eq_right (by simpa using Ne.symm hb)] at hi
          omega
        intro h h'
        by_cases ha : a = t
        · exact hz (fun e => haa (ha.trans e.symm)) _ h'
        · exact hz ha _ h
      · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hpl
        have shift : ∀ {b w}, HoldsAt (lockAll (secsOf ((t, T) :: Q) b))
            (((List.replicate (critical T).length t ++ σ).take ((critical T).length + p)).count b)
              v w → HoldsAt (lockAll (secsOf Q b)) ((σ.take p).count b) v w := by
          intro b w h
          rw [List.take_append, List.length_replicate, List.take_of_length_le (by simp),
            Nat.add_sub_cancel_left, List.count_append, List.count_replicate] at h
          by_cases hb : b = t
          · subst hb
            rw [ite_eq_left (by simp), ht] at h
            exact (holdsAt_append_right ((lockedWF_critical T).2.2 _ _)).1 h
          · rw [ite_eq_right (by simpa using Ne.symm hb), Nat.zero_add, hne hb] at h
            exact h
        intro h h'
        refine h₂ p ?_ a a' haa v m m' (shift h) (shift h')
        simp only [List.length_append, List.length_replicate] at hp
        omega
    · rw [strip_replicate t σ (critical T) _ _ ht, ← hR, h₃, actions_critical]
      rfl

/-! ### Serial schedules of critical sections -/

private theorem filter_flat (Q : List (ℕ × List Act)) (t : ℕ) :
    ((flat Q).filter fun a => a.1 == t) = (secsOf Q t).flatten.map fun a => (t, a.1, a.2) := by
  induction Q with
  | nil => rfl
  | cons q Q ih =>
    have e : flat (q :: Q) = (q.2.map fun a => (q.1, a.1, a.2)) ++ flat Q := rfl
    rw [e, List.filter_append, ih, secsOf_cons]
    by_cases h : q.1 = t
    · subst h
      simp [List.filter_map, Function.comp_def]
    · simp [h, List.filter_map, Function.comp_def]

private theorem txn_flat (Q : List (ℕ × List Act)) (t : ℕ) :
    txn (flat Q) t = (secsOf Q t).flatten := by
  unfold txn
  rw [filter_flat, List.map_map]
  exact List.map_id _

private theorem serial_flat (Q : List (ℕ × List Act)) (π : List ℕ) :
    serial (flat Q) π = flat (π.map fun t => (t, (secsOf Q t).flatten)) := by
  unfold serial flat
  rw [List.flatMap_map]
  exact List.flatMap_congr fun t _ => filter_flat Q t

-- Whole transactions run one after another.
private theorem foldl_flat {T : ℕ → List Act} : ∀ {l : List ℕ} {s : RunState}, l.Nodup →
    (∀ j ∈ l, s.cnt j = 0 ∧ s.args j = []) →
      ((flat (l.map fun j => (j, T j))).foldl RunState.step s).store = sweep T l s.store ∧
        ∀ i ∉ l, ((flat (l.map fun j => (j, T j))).foldl RunState.step s).cnt i = s.cnt i ∧
          ((flat (l.map fun j => (j, T j))).foldl RunState.step s).args i = s.args i
  | [], _, _, _ => ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | j :: l, s, hl, hs => by
    obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
    have e : flat ((j :: l).map fun j => (j, T j)) =
        ((T j).map fun a => (j, a.1, a.2)) ++ flat (l.map fun j => (j, T j)) := rfl
    obtain ⟨h₁, h₂⟩ := foldl_step j (T j) s
    obtain ⟨hc, ha⟩ := hs j (by simp)
    rw [hc, ha] at h₁
    obtain ⟨g₁, g₂⟩ := foldl_flat (T := T) (l := l)
      (s := ((T j).map fun a => (j, a.1, a.2)).foldl RunState.step s) hl (fun i hi => by
        have hij : i ≠ j := fun e => hj (e ▸ hi)
        rw [(h₂ i hij).1, (h₂ i hij).2]
        exact hs i (List.mem_cons_of_mem _ hi))
    rw [e, List.foldl_append]
    refine ⟨by rw [g₁, h₁, sweep_cons], fun i hi => ?_⟩
    simp only [List.mem_cons, not_or] at hi
    rw [(g₂ i hi.2).1, (g₂ i hi.2).2]
    exact h₂ i hi.1

/-! ### The schedule of the reduction -/

-- The critical sections of transaction `u`: transaction `0` has two of them, one for each of its
-- two writes.
private def secs (K : ℕ → List ℕ) (L u : ℕ) : List (List Act) :=
  if u = 0 then [[(0, true)], [(4 * L, true)]] else [block K u]

-- The pieces of the schedule: the first write of transaction `0`, the transactions `1, ...,
-- 4 L - 1` one after another, and the second write of transaction `0`.
private def pieces (K : ℕ → List ℕ) (L : ℕ) : List (ℕ × List Act) :=
  (0, [(0, true)]) :: ((List.range' 1 (4 * L - 1)).map fun u => (u, block K u)) ++
    [(0, [(4 * L, true)])]

private theorem secsOf_append (Q Q' : List (ℕ × List Act)) (t : ℕ) :
    secsOf (Q ++ Q') t = secsOf Q t ++ secsOf Q' t := by
  simp [secsOf]

private theorem secsOf_map {T : ℕ → List Act} {l : List ℕ} (hl : l.Nodup) (t : ℕ) :
    secsOf (l.map fun u => (u, T u)) t = if t ∈ l then [T t] else [] := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    obtain ⟨hu, hl⟩ := List.nodup_cons.1 hl
    rw [List.map_cons, secsOf_cons, ih hl]
    by_cases h : u = t
    · subst h
      simp [hu]
    · simp [h, Ne.symm h]

private theorem secsOf_pieces {K : ℕ → List ℕ} {L : ℕ} (t : ℕ) :
    secsOf (pieces K L) t = if t < 4 * L ∨ t = 0 then secs K L t else [] := by
  unfold pieces
  rw [secsOf_append, secsOf_cons, secsOf_map List.nodup_range', secsOf_cons]
  simp only [List.mem_range'_1, secs]
  by_cases h : t = 0
  · subst h
    simp [secsOf]
  · by_cases ht : t < 4 * L
    · rw [ite_eq_right (Ne.symm h), ite_eq_right (Ne.symm h), ite_eq_left (by omega),
        ite_eq_left (.inl ht), ite_eq_right h]
      simp [secsOf]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right (Ne.symm h), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      simp [secsOf]

/-! ### A safe locking policy -/

-- Every transaction of the schedule runs in its critical sections; the policy allows no other
-- transaction.
private def policy (K : ℕ → List ℕ) (L : ℕ) (T : List Act) : Set (List (LockedStep Unit Unit)) :=
  {R | ∃ u < 4 * L, T = (secs K L u).flatten ∧ R = lockAll (secs K L u)}

private theorem isLockingPolicy_policy (K : ℕ → List ℕ) (L : ℕ) : IsLockingPolicy (policy K L) := by
  rintro T R ⟨u, -, rfl, rfl⟩
  exact ⟨actions_lockAll _, lockedWF_lockAll _⟩

private theorem produces_policy (K : ℕ → List ℕ) {L : ℕ} (hL : 0 < L) :
    Produces (fun _ _ => False) (policy K L) (4 * L) (flat (pieces K L)) := by
  obtain ⟨σ, h₁, h₂⟩ := exists_legal (pieces K L)
  have hs : ∀ t < 4 * L, secsOf (pieces K L) t = secs K L t := fun t ht => by
    rw [secsOf_pieces, ite_eq_left (.inl ht)]
  have hget : (fun t => ((List.range (4 * L)).map fun u => lockAll (secs K L u)).getD t []) =
      fun t => lockAll (secsOf (pieces K L) t) := by
    funext t
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases Nat.lt_or_ge t (4 * L) with ht | ht
    · rw [List.getElem?_range ht, hs t ht]
      rfl
    · rw [List.getElem?_eq_none (by simpa using ht), secsOf_pieces, ite_eq_right (by omega)]
      rfl
  refine ⟨(List.range (4 * L)).map fun u => lockAll (secs K L u), by simp, fun t ht => ?_, σ, ?_,
    ?_⟩
  · refine ⟨t, ht, ?_, ?_⟩
    · rw [txn_flat, hs t ht]
    · have := congrFun hget t
      rw [this, hs t ht]
  · rw [isLegal_iff, hget]
    exact h₁
  · rw [deleteLocks_eq, hget, h₂]

private theorem isSerializable_of_store {n : ℕ} {S : Schedule} {π : List ℕ}
    (hπ : π.Perm (List.range n)) (h : (run S).store = (run (serial S π)).store) :
    IsSerializable n S :=
  ⟨π, hπ, fun x => by rw [(run_spec S).1, (run_spec _).1, h]⟩

private theorem mem_map_fst {Q : List (ℕ × List Act)} {t : ℕ} :
    t ∈ Q.map Prod.fst ↔ secsOf Q t ≠ [] := by
  simp [secsOf, List.filter_eq_nil_iff]

private theorem count_map_fst (Q : List (ℕ × List Act)) (t : ℕ) :
    (Q.map Prod.fst).count t = (secsOf Q t).length := by
  rw [secsOf, List.length_map, List.count, List.countP_map, List.countP_eq_length_filter]
  rfl

-- Pieces of pairwise different transactions, each of which is a whole transaction.
private theorem eq_map_of_secsOf {T : ℕ → List Act} {Q : List (ℕ × List Act)}
    (h : ∀ q ∈ Q, secsOf Q q.1 = [T q.1]) : Q = (Q.map Prod.fst).map fun t => (t, T t) := by
  rw [List.map_map]
  refine (List.map_id Q).symm.trans (List.map_congr_left fun q hq => ?_)
  have : q.2 ∈ secsOf Q q.1 := List.mem_map_of_mem (List.mem_filter.2 ⟨hq, by simp⟩)
  rw [h q hq, List.mem_singleton] at this
  exact Prod.ext rfl this

private theorem isSSRSafe_policy {K : ℕ → List ℕ} (hK : Kills K) {L : ℕ}
    (hf : ¬ ∃ f : ℕ → ℕ, (∀ ℓ < L, f ℓ % 4 ≠ 0 ∧ f ℓ / 4 = ℓ) ∧
      ∀ ℓ < L, ∀ ℓ' < L, f ℓ ∉ K (f ℓ')) :
    IsSSRSafe (fun _ _ => False) (policy K L) := by
  classical
  intro Ts hnd _ Ls hlen hmem σ hσ
  set n := Ts.length
  -- the transaction of the reduction behind each member of the set
  choose! u hu using hmem
  have hinj : ∀ i < n, ∀ j < n, u i = u j → i = j := by
    intro i hi j hj hij
    have h₁ := (hu i hi).2.1
    have h₂ := (hu j hj).2.1
    rw [hij, ← h₂, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h₁
    exact (List.Nodup.getElem_inj_iff hnd).1 h₁
  have hget : (fun t => Ls.getD t []) =
      fun t => lockAll (if t < n then secs K L (u t) else []) := by
    funext t
    split_ifs with ht
    · exact (hu t ht).2.2
    · rw [List.getD_eq_default _ _ (by omega)]
      rfl
  rw [isLegal_iff, hget] at hσ
  obtain ⟨Q, hQ, hsec⟩ := exists_sections σ.length σ _ le_rfl hσ
  rw [deleteLocks_eq, hget, hQ]
  replace hsec : ∀ t, secsOf Q t = if t < n then secs K L (u t) else [] := hsec
  set T : ℕ → List Act := fun j => (secs K L (u j)).flatten with hT
  have hTb : ∀ j, u j ≠ 0 → T j = block K (u j) := fun j hj => by simp [hT, secs, hj]
  have hlt : ∀ q ∈ Q, q.1 < n := by
    intro q hq
    by_contra hcon
    have : q.1 ∈ Q.map Prod.fst := List.mem_map_of_mem hq
    rw [mem_map_fst, hsec, ite_eq_right hcon] at this
    exact this rfl
  -- a serial schedule of the transactions
  have hserial : ∀ π : List ℕ, π.Perm (List.range n) →
      serial (flat Q) π = flat (π.map fun j => (j, T j)) := by
    intro π hπ
    rw [serial_flat]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    rw [hsec, ite_eq_left (List.mem_range.1 (hπ.subset hj))]
  have hrun : ∀ π : List ℕ, π.Perm (List.range n) →
      (run (serial (flat Q) π)).store = sweep T π .init := by
    intro π hπ
    rw [hserial π hπ]
    exact (foldl_flat (hπ.nodup_iff.2 List.nodup_range) fun _ _ => ⟨rfl, rfl⟩).1
  by_cases h0 : ∃ j < n, u j = 0
  · obtain ⟨j₀, hj₀, hu₀⟩ := h0
    have hT₀ : T j₀ = [(0, true), (4 * L, true)] := by simp [hT, secs, hu₀]
    have hne : ∀ j < n, j ≠ j₀ → u j ≠ 0 := fun j hj hjj h =>
      hjj (hinj j hj j₀ hj₀ (h.trans hu₀.symm))
    -- the two pieces of transaction `0` split the schedule into three parts
    have hs₀ := hsec j₀
    rw [ite_eq_left hj₀, secs, ite_eq_left hu₀, secsOf, List.map_eq_cons_iff] at hs₀
    obtain ⟨⟨t₁, T₁⟩, Q₁, hs₀, rfl, hs₁⟩ := hs₀
    obtain ⟨a, Q', rfl, ha, ht₁, rfl⟩ := List.filter_eq_cons_iff.1 hs₀
    rw [List.map_eq_cons_iff] at hs₁
    obtain ⟨⟨t₂, T₂⟩, Q₂, hs₁, rfl, hs₂⟩ := hs₁
    obtain ⟨b, c, rfl, hb, ht₂, hc⟩ := List.filter_eq_cons_iff.1 hs₁
    rw [List.map_eq_nil_iff] at hs₂
    subst hs₂
    rw [List.filter_eq_nil_iff] at hc
    simp only [beq_iff_eq] at ha hb hc ht₁ ht₂
    obtain rfl := ht₁.symm
    obtain rfl := ht₂.symm
    have hwhole : ∀ q ∈ a ++ (j₀, [(0, true)]) :: (b ++ (j₀, [(4 * L, true)]) :: c),
        q.1 ≠ j₀ → secsOf (a ++ (j₀, [(0, true)]) :: (b ++ (j₀, [(4 * L, true)]) :: c)) q.1 =
          [T q.1] := by
      intro q hq hqj
      have := hne q.1 (hlt q hq) hqj
      rw [hsec, ite_eq_left (hlt q hq), hTb _ this, secs, ite_eq_right this]
    have hpart : ∀ d : List (ℕ × List Act), (∀ q ∈ d, q.1 ≠ j₀) → (∀ q ∈ d, q ∈
        a ++ (j₀, [(0, true)]) :: (b ++ (j₀, [(4 * L, true)]) :: c)) →
          d = (d.map Prod.fst).map fun t => (t, T t) := by
      intro d hd hdQ
      rw [List.map_map]
      refine (List.map_id d).symm.trans (List.map_congr_left fun q hq => ?_)
      have h₁ : q.2 ∈ secsOf (a ++ (j₀, [(0, true)]) :: (b ++ (j₀, [(4 * L, true)]) :: c)) q.1 :=
        List.mem_map_of_mem (List.mem_filter.2 ⟨hdQ q hq, by simp⟩)
      rw [hwhole q (hdQ q hq) (hd q hq), List.mem_singleton] at h₁
      exact Prod.ext rfl h₁
    have hcount : ∀ t, ((a.map Prod.fst ++ (b.map Prod.fst ++ c.map Prod.fst)).count t) =
        if t < n ∧ t ≠ j₀ then 1 else 0 := by
      intro t
      have h₁ := count_map_fst (a ++ (j₀, [(0, true)]) :: (b ++ (j₀, [(4 * L, true)]) :: c)) t
      rw [hsec] at h₁
      simp only [List.map_append, List.map_cons, List.count_append, List.count_cons,
        beq_iff_eq] at h₁ ⊢
      by_cases ht : t = j₀
      · subst ht
        have z : ∀ d : List (ℕ × List Act), (∀ q ∈ d, q.1 ≠ t) → (d.map Prod.fst).count t = 0 := by
          intro d hd
          rw [List.count_eq_zero]
          intro h
          obtain ⟨q, hq, hqt⟩ := List.mem_map.1 h
          exact hd q hq hqt
        rw [z a ha, z b hb, z c hc]
        simp
      · by_cases htn : t < n
        · rw [ite_eq_left htn, secs, ite_eq_right (hne t htn ht)] at h₁
          simp only [Ne.symm ht, ↓reduceIte, List.length_singleton] at h₁
          simp only [htn, ht, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          omega
        · rw [ite_eq_right htn] at h₁
          simp only [Ne.symm ht, ↓reduceIte, List.length_nil] at h₁
          simp only [htn, false_and, ↓reduceIte]
          omega
    have hnd' : (a.map Prod.fst ++ (b.map Prod.fst ++ c.map Prod.fst)).Nodup :=
      List.nodup_iff_count_le_one.2 fun t => by rw [hcount]; split_ifs <;> omega
    have hmem' : ∀ t ∈ a.map Prod.fst ++ (b.map Prod.fst ++ c.map Prod.fst), t < n ∧ t ≠ j₀ := by
      intro t ht
      have := List.count_pos_iff.2 ht
      rw [hcount] at this
      by_contra hcon
      rw [ite_eq_right hcon] at this
      omega
    obtain ⟨hna, hnbc, hdisj⟩ := List.nodup_append.1 hnd'
    obtain ⟨hnb, hnc, hdisj'⟩ := List.nodup_append.1 hnbc
    have hbm : ∀ j ∈ b.map Prod.fst, j < n ∧ j ≠ j₀ := fun j hj =>
      hmem' j (List.mem_append_right _ (List.mem_append_left _ hj))
    obtain ⟨π, hπ, hst⟩ := exists_serial_middle (K := K) (u := u) (T := T) hK (L := L)
      (b := b.map Prod.fst) (j₀ := j₀) (fun j hj => hTb j (hne j (hbm j hj).1 (hbm j hj).2)) hT₀
      (List.Nodup.map_on (fun i hi j hj h => hinj i (hbm i hi).1 j (hbm j hj).1 h) hnb)
      (fun j hj => ⟨Nat.pos_of_ne_zero (hne j (hbm j hj).1 (hbm j hj).2), (hu j (hbm j hj).1).1⟩) hf
    have hperm : (a.map Prod.fst ++ (π ++ c.map Prod.fst)).Perm (List.range n) := by
      rw [List.perm_iff_count]
      intro t
      have h₁ := hcount t
      have h₂ := hπ.count_eq t
      simp only [List.count_append, List.count_cons, beq_iff_eq] at h₁ h₂ ⊢
      rw [h₂, List.nodup_range.count]
      simp only [List.mem_range]
      by_cases ht : t = j₀
      · subst ht
        simp only [hj₀, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at h₁ ⊢
        omega
      · simp only [ht, Ne.symm ht, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at h₁ ⊢
        omega
    refine isSerializable_of_store hperm ?_
    rw [hrun _ hperm, sweep_append, sweep_append, ← hst]
    -- run the schedule
    have ea := congrArg flat (hpart a ha fun q hq => by simp [hq])
    have eb := congrArg flat (hpart b hb fun q hq => by simp [hq])
    have ec := congrArg flat (hpart c hc fun q hq => by simp [hq])
    have e : flat (a ++ (j₀, [(0, true)]) :: (b ++ (j₀, [(4 * L, true)]) :: c)) =
        flat a ++ ([(j₀, 0, true)] ++ (flat b ++ ([(j₀, 4 * L, true)] ++ flat c))) := by
      simp [flat]
    have hja : j₀ ∉ a.map Prod.fst := fun h => (hmem' j₀ (List.mem_append_left _ h)).2 rfl
    have hjb : j₀ ∉ b.map Prod.fst := fun h => (hbm j₀ h).2 rfl
    rw [e]
    unfold run
    rw [List.foldl_append, List.foldl_append, List.foldl_append, List.foldl_append, ea, eb, ec]
    obtain ⟨a₁, a₂⟩ := foldl_flat (T := T) (s := RunState.init) hna fun _ _ => ⟨rfl, rfl⟩
    set sa := (flat ((a.map Prod.fst).map fun j => (j, T j))).foldl RunState.step RunState.init
    obtain ⟨b₁, b₂⟩ := foldl_flat (T := T) (s := sa.step (j₀, 0, true)) hnb fun j hj => by
      have hjj := (hbm j hj).2
      have hja' : j ∉ a.map Prod.fst := fun h => hdisj j h j (List.mem_append_left _ hj) rfl
      simp only [RunState.step, ↓reduceIte, update_of_ne hjj]
      exact ⟨(a₂ j hja').1, (a₂ j hja').2⟩
    simp only [List.foldl_cons, List.foldl_nil]
    set sb := (flat ((b.map Prod.fst).map fun j => (j, T j))).foldl RunState.step
      (sa.step (j₀, 0, true))
    obtain ⟨c₁, -⟩ := foldl_flat (T := T) (s := sb.step (j₀, 4 * L, true)) hnc fun j hj => by
      have hjj := (hmem' j (List.mem_append_right _ (List.mem_append_right _ hj))).2
      have hja' : j ∉ a.map Prod.fst := fun h => hdisj j h j (List.mem_append_right _ hj) rfl
      have hjb' : j ∉ b.map Prod.fst := fun h => hdisj' j h j hj rfl
      simp only [RunState.step, ↓reduceIte, update_of_ne hjj]
      rw [(b₂ j hjb').1, (b₂ j hjb').2]
      simp only [RunState.step, ↓reduceIte, update_of_ne hjj]
      exact ⟨(a₂ j hja').1, (a₂ j hja').2⟩
    rw [c₁]
    congr 1
    have hcnt : sb.cnt j₀ = 1 := by
      rw [(b₂ j₀ hjb).1]
      simp only [RunState.step, update_self]
      rw [(a₂ j₀ hja).1]
      rfl
    have hargs : sb.args j₀ = [] := by
      rw [(b₂ j₀ hjb).2]
      simp only [RunState.step, ↓reduceIte]
      rw [(a₂ j₀ hja).2]
      rfl
    have ha0 : (sa.step (j₀, 0, true)).store = update sa.store 0 (.app j₀ 0 []) := by
      simp only [RunState.step, ↓reduceIte]
      rw [(a₂ j₀ hja).1, (a₂ j₀ hja).2]
      rfl
    have hb0 : (sb.step (j₀, 4 * L, true)).store = update sb.store (4 * L) (.app j₀ 1 []) := by
      simp only [RunState.step, ↓reduceIte, hcnt, hargs]
    rw [hb0, b₁, ha0, a₁]
    rfl
  · push Not at h0
    have hone : ∀ q ∈ Q, secsOf Q q.1 = [T q.1] := by
      intro q hq
      have := h0 q.1 (hlt q hq)
      rw [hsec, ite_eq_left (hlt q hq), hTb _ this, secs, ite_eq_right this]
    have hperm : (Q.map Prod.fst).Perm (List.range n) := by
      rw [List.perm_iff_count]
      intro t
      rw [count_map_fst, hsec, List.nodup_range.count]
      simp only [List.mem_range]
      split_ifs with ht
      · rw [secs, ite_eq_right (h0 t ht)]
        rfl
      · rfl
    refine isSerializable_of_store hperm ?_
    rw [hserial _ hperm, ← eq_map_of_secsOf hone]

/-! ### Restricting a legal schedule to some of its transactions -/

section Project

variable {LV M : Type} {inv : ℕ → Option ℕ}

private theorem count_filterMap_inv (hinv : ∀ t t' j, inv t = some j → inv t' = some j → t = t')
    {t j : ℕ} (h : inv t = some j) (σ : List ℕ) : (σ.filterMap inv).count j = σ.count t := by
  induction σ with
  | nil => rfl
  | cons a σ ih =>
    rw [List.count_cons]
    by_cases ha : a = t
    · subst ha
      simp [h, ih]
    · cases hj : inv a with
      | none => simp [hj, ih, ha]
      | some i =>
        have : i ≠ j := fun e => ha (hinv a t j (by rw [hj, e]) h)
        simp [hj, ih, ha, this]

private theorem exists_take_filterMap : ∀ (σ : List ℕ) (p : ℕ), p ≤ (σ.filterMap inv).length →
    ∃ q ≤ σ.length, (σ.take q).filterMap inv = (σ.filterMap inv).take p
  | [], p, _ => ⟨0, le_rfl, by simp⟩
  | t :: σ, p, h => by
    cases hj : inv t with
    | none =>
      rw [List.filterMap_cons_none hj] at h ⊢
      obtain ⟨q, hq, e⟩ := exists_take_filterMap σ p h
      exact ⟨q + 1, by simpa using hq, by rw [List.take_succ_cons, List.filterMap_cons_none hj, e]⟩
    | some i =>
      rw [List.filterMap_cons_some hj] at h ⊢
      cases p with
      | zero => exact ⟨0, by simp, by simp⟩
      | succ p =>
        obtain ⟨q, hq, e⟩ := exists_take_filterMap σ p (by simpa using h)
        exact ⟨q + 1, by simpa using hq, by
          rw [List.take_succ_cons, List.filterMap_cons_some hj, e, List.take_succ_cons]⟩

private theorem legalFor_project (hinv : ∀ t t' j, inv t = some j → inv t' = some j → t = t')
    {compat : M → M → Prop} {R R' : ℕ → List (LockedStep LV M)}
    (h : ∀ t j, inv t = some j → R' j = R t) (h' : ∀ j, (∀ t, inv t ≠ some j) → R' j = [])
    {σ : List ℕ} (hσ : LegalFor compat R σ) : LegalFor compat R' (σ.filterMap inv) := by
  constructor
  · intro j
    by_cases hj : ∃ t, inv t = some j
    · obtain ⟨t, ht⟩ := hj
      rw [count_filterMap_inv hinv ht, h t j ht]
      exact hσ.1 t
    · push Not at hj
      rw [h' j hj, List.length_nil, List.count_eq_zero]
      intro hmem
      obtain ⟨t, -, ht⟩ := List.mem_filterMap.1 hmem
      exact hj t ht
  · intro p hp i j hij v m m' hi hj
    obtain ⟨q, hq, e⟩ := exists_take_filterMap (inv := inv) σ p hp
    have key : ∀ {k w}, HoldsAt (R' k) (((σ.filterMap inv).take p).count k) v w →
        ∃ t, inv t = some k ∧ HoldsAt (R t) ((σ.take q).count t) v w := by
      intro k w hk
      by_cases hkt : ∃ t, inv t = some k
      · obtain ⟨t, ht⟩ := hkt
        refine ⟨t, ht, ?_⟩
        rwa [← e, count_filterMap_inv hinv ht, h t k ht] at hk
      · push Not at hkt
        rw [h' k hkt] at hk
        obtain ⟨l, -, hl, -⟩ := hk
        simp at hl
    obtain ⟨t, ht, hi⟩ := key hi
    obtain ⟨t', ht', hj⟩ := key hj
    refine hσ.2 q hq t t' (fun e => hij ?_) v m m' hi hj
    rw [e, ht'] at ht
    exact (Option.some.inj ht).symm

private theorem strip_project (hinv : ∀ t t' j, inv t = some j → inv t' = some j → t = t') :
    ∀ (σ : List ℕ) (R R' : ℕ → List (LockedStep LV M)), (∀ t j, inv t = some j → R' j = R t) →
      strip R' (σ.filterMap inv) = (strip R σ).filterMap fun a => (inv a.1).map fun j => (j, a.2)
  | [], R, R', _ => rfl
  | t :: σ, R, R', h => by
    rw [strip_cons, List.filterMap_append]
    cases hj : inv t with
    | none =>
      rw [List.filterMap_cons_none hj,
        strip_project hinv σ (update R t (R t).tail) R' fun a j ha => by
          rw [h a j ha, update_of_ne]
          rintro rfl
          rw [hj] at ha
          cases ha]
      rcases hs : (R t)[0]? with _ | (a | _ | _) <;> simp [visible, hj]
    | some i =>
      rw [List.filterMap_cons_some hj, strip_cons, h t i hj,
        strip_project hinv σ (update R t (R t).tail) _ fun a j ha => by
          by_cases hat : a = t
          · subst hat
            obtain rfl : i = j := Option.some.inj (hj.symm.trans ha)
            simp
          · have hji : j ≠ i := fun e => hat (hinv a t i (e ▸ ha) hj)
            rw [update_of_ne hat, update_of_ne hji, h a j ha]]
      congr 1
      rcases hs : (R t)[0]? with _ | (a | _ | _) <;> simp [visible, hj]

end Project

/-! ### A path of reading transactions makes the schedule bad -/

private theorem exec_map_true {t : ℕ} : ∀ (l : List ℕ) (Q : List Act) (k : ℕ) (r : List Value)
    (s : Store), ∃ s', (∀ x ∉ l, s' x = s x) ∧
      exec t k r (l.map (fun v => (v, true)) ++ Q) s = exec t (k + l.length) r Q s'
  | [], Q, k, r, s => ⟨s, fun _ _ => rfl, rfl⟩
  | v :: l, Q, k, r, s => by
    obtain ⟨s', h₁, h₂⟩ := exec_map_true (t := t) l Q (k + 1) r (update s v (.app t k r))
    refine ⟨s', fun x hx => ?_, ?_⟩
    · simp only [List.mem_cons, not_or] at hx
      rw [h₁ x hx.2, update_of_ne hx.1]
    · rw [List.map_cons, List.cons_append]
      simp only [exec]
      rw [h₂, List.length_cons]
      congr 1
      omega

-- The final write of a reading transaction records the values of the two entities it reads.
private theorem exec_block_self {K : ℕ → List ℕ} (hK : Kills K) {t u : ℕ} (hu : u % 4 ≠ 0)
    (s : Store) :
    exec t 0 [] (block K u) s u =
      .app t ((K u).length + 2) [s (4 * (u / 4)), s (4 * (u / 4) + 4)] := by
  unfold block
  obtain ⟨s', h₁, h₂⟩ := exec_map_true (t := t) (K u)
    ((if u % 4 = 0 then [] else [(4 * (u / 4), false), (4 * (u / 4) + 4, false)]) ++ [(u, true)])
      0 [] s
  rw [h₂, ite_eq_right hu]
  simp only [List.cons_append, List.nil_append, exec, update_self, Nat.zero_add]
  rw [h₁ _ fun h => hK.node h (by omega), h₁ _ fun h => hK.node h (by omega)]

section Path

variable {K : ℕ → List ℕ} {L : ℕ} {f : ℕ → ℕ}

-- The transactions kept from the schedule: those that only write, and the path `f`.
private def kept (f : ℕ → ℕ) (j : ℕ) : ℕ := if j % 2 = 0 then 4 * (j / 2) else f (j / 2)

private theorem kept_div (hf : ∀ ℓ < L, f ℓ % 4 ≠ 0 ∧ f ℓ / 4 = ℓ) {j : ℕ} (hj : j < 2 * L) :
    kept f j / 4 = j / 2 ∧ (kept f j % 4 = 0 ↔ j % 2 = 0) := by
  unfold kept
  have := hf (j / 2) (by omega)
  split_ifs with h
  · omega
  · exact ⟨this.2, by simp [this.1, h]⟩

private theorem kept_lt (hf : ∀ ℓ < L, f ℓ % 4 ≠ 0 ∧ f ℓ / 4 = ℓ) {i j : ℕ} (hij : i < j)
    (hj : j < 2 * L) : kept f i < kept f j := by
  have h₁ := kept_div hf (show i < 2 * L by omega)
  have h₂ := kept_div hf hj
  by_cases hi : i % 2 = 0
  · have := h₁.2.2 hi
    by_cases hj' : j % 2 = 0
    · have := h₂.2.2 hj'
      omega
    · have := mt h₂.2.1 hj'
      omega
  · have := mt h₁.2.1 hi
    omega

-- The position of transaction `t` among the kept ones.
private def place (f : ℕ → ℕ) (L t : ℕ) : Option ℕ :=
  (List.range (2 * L)).find? fun j => kept f j == t

private theorem place_eq_some (hf : ∀ ℓ < L, f ℓ % 4 ≠ 0 ∧ f ℓ / 4 = ℓ) {t j : ℕ} :
    place f L t = some j ↔ j < 2 * L ∧ kept f j = t := by
  constructor
  · intro h
    exact ⟨List.mem_range.1 (List.mem_of_find?_eq_some h), by simpa using List.find?_some h⟩
  · rintro ⟨hj, rfl⟩
    unfold place
    cases h : (List.range (2 * L)).find? fun i => kept f i == kept f j with
    | none =>
      have := List.find?_eq_none.1 h j (List.mem_range.2 hj)
      simp at this
    | some i =>
      have h₁ := List.mem_range.1 (List.mem_of_find?_eq_some h)
      have h₂ : kept f i = kept f j := by simpa using List.find?_some h
      rcases Nat.lt_trichotomy i j with hij | rfl | hij
      · have := kept_lt hf hij hj
        omega
      · rfl
      · have := kept_lt hf hij h₁
        omega

private theorem filterMap_place (hf : ∀ ℓ < L, f ℓ % 4 ≠ 0 ∧ f ℓ / 4 = ℓ) :
    (List.range' 1 (4 * L - 1)).filterMap (place f L) = List.range' 1 (2 * L - 1) := by
  have hs : ((List.range' 1 (4 * L - 1)).filterMap (place f L)).Pairwise (· < ·) := by
    rw [List.pairwise_filterMap]
    refine List.Pairwise.imp (fun {a b} hab i hi j hj => ?_) List.pairwise_lt_range'
    rw [place_eq_some hf] at hi hj
    by_contra hcon
    rcases Nat.lt_or_ge j i with h | h
    · have := kept_lt hf h hi.1
      omega
    · obtain rfl : i = j := by omega
      omega
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h h' => absurd h h'.asymm) hs
    List.pairwise_lt_range' ?_
  rw [List.perm_ext_iff_of_nodup (hs.imp fun h => h.ne) List.nodup_range']
  intro j
  simp only [List.mem_filterMap, List.mem_range'_1, place_eq_some hf]
  constructor
  · rintro ⟨a, ha, hj, rfl⟩
    have : j ≠ 0 := by
      rintro rfl
      simp [kept] at ha
    omega
  · intro hj
    have h₁ := kept_lt hf (show 0 < j by omega) (by omega)
    have h₂ := (kept_div hf (show j < 2 * L by omega)).1
    exact ⟨kept f j, by omega, by omega, rfl⟩

-- The transactions of the restricted schedule.
private def keptTxn (K : ℕ → List ℕ) (L : ℕ) (f : ℕ → ℕ) (j : ℕ) : List Act :=
  if j = 0 then [(0, true), (4 * L, true)] else block K (kept f j)

private theorem mem_keptTxn_zero (hK : Kills K) (hf : ∀ ℓ < L, f ℓ % 4 ≠ 0 ∧ f ℓ / 4 = ℓ) {j ℓ : ℕ}
    (hj : j < 2 * L) (hℓ : ℓ ≤ L) :
    (4 * ℓ, true) ∈ keptTxn K L f j ↔ j = 2 * ℓ ∧ ℓ < L ∨ j = 0 ∧ ℓ = L := by
  have hd := kept_div hf hj
  unfold keptTxn
  split_ifs with h
  · subst h
    simp only [List.mem_cons, Prod.mk.injEq, and_true, List.not_mem_nil, or_false, true_and]
    constructor <;> intro h <;> omega
  · rw [mem_block_true]
    have : 4 * ℓ ∉ K (kept f j) := fun hk => hK.node hk (by omega)
    simp only [this, false_or]
    constructor
    · intro e
      have := hd.2.1 (by omega)
      omega
    · intro e
      have := hd.2.2 (by omega)
      omega

private theorem mem_keptTxn_path (hK : Kills K) (hf : ∀ ℓ < L, f ℓ % 4 ≠ 0 ∧ f ℓ / 4 = ℓ)
    (hk : ∀ ℓ < L, ∀ ℓ' < L, f ℓ ∉ K (f ℓ')) {j ℓ : ℕ} (hj : j < 2 * L) (hℓ : ℓ < L) :
    (f ℓ, true) ∈ keptTxn K L f j ↔ j = 2 * ℓ + 1 := by
  have hd := kept_div hf hj
  have hfℓ := hf ℓ hℓ
  unfold keptTxn
  split_ifs with h
  · subst h
    simp only [List.mem_cons, Prod.mk.injEq, and_true, List.not_mem_nil, or_false]
    omega
  · rw [mem_block_true]
    by_cases h2 : j % 2 = 0
    · rw [hK.sep (hd.2.2 h2)]
      have := hd.2.2 h2
      simp only [List.not_mem_nil, false_or]
      constructor
      · intro e
        omega
      · omega
    · have e : kept f j = f (j / 2) := by simp [kept, h2]
      rw [e]
      simp only [hk ℓ hℓ (j / 2) (by omega), false_or]
      constructor
      · intro h
        have := (hf (j / 2) (by omega)).2
        rw [← h, hfℓ.2] at this
        omega
      · intro h
        rw [show j / 2 = ℓ by omega]

-- Whatever runs before and after the reading transaction of layer `ℓ`, its last write records the
-- values it read.
private theorem sweep_path (hK : Kills K) (hf : ∀ ℓ < L, f ℓ % 4 ≠ 0 ∧ f ℓ / 4 = ℓ)
    (hk : ∀ ℓ < L, ∀ ℓ' < L, f ℓ ∉ K (f ℓ')) {ℓ : ℕ} (hℓ : ℓ < L) {α β : List ℕ}
    (hβ : ∀ j ∈ β, j < 2 * L ∧ j ≠ 2 * ℓ + 1) (s : Store) :
    sweep (keptTxn K L f) (α ++ (2 * ℓ + 1) :: β) s (f ℓ) =
      .app (2 * ℓ + 1) ((K (f ℓ)).length + 2)
        [sweep (keptTxn K L f) α s (4 * ℓ), sweep (keptTxn K L f) α s (4 * (ℓ + 1))] := by
  rw [sweep_append, sweep_cons, sweep_of_not_mem fun j hj hm =>
    (hβ j hj).2 ((mem_keptTxn_path hK hf hk (hβ j hj).1 hℓ).1 hm)]
  have e : keptTxn K L f (2 * ℓ + 1) = block K (f ℓ) := by
    unfold keptTxn
    rw [ite_eq_right (by omega)]
    congr 1
    unfold kept
    rw [ite_eq_right (by omega), show (2 * ℓ + 1) / 2 = ℓ by omega]
  rw [e, exec_block_self hK (hf ℓ hℓ).1, (hf ℓ hℓ).2]
  rfl

private theorem not_isSerializable_kept (hK : Kills K) (hL : 0 < L)
    (hf : ∀ ℓ < L, f ℓ % 4 ≠ 0 ∧ f ℓ / 4 = ℓ) (hk : ∀ ℓ < L, ∀ ℓ' < L, f ℓ ∉ K (f ℓ')) :
    ¬ IsSerializable (2 * L) (flat ((0, [(0, true)]) ::
      ((List.range' 1 (2 * L - 1)).map fun j => (j, keptTxn K L f j)) ++
        [(0, [(4 * L, true)])])) := by
  rintro ⟨π, hπ, h⟩
  set l := List.range' 1 (2 * L - 1) with hl
  set Q := (0, [(0, true)]) :: (l.map fun j => (j, keptTxn K L f j)) ++ [(0, [(4 * L, true)])]
  have hln : l.Nodup := List.nodup_range'
  have hlm : ∀ j ∈ l, 1 ≤ j ∧ j < 2 * L := fun j hj => by
    rw [hl, List.mem_range'_1] at hj
    omega
  have hπn : π.Nodup := hπ.nodup_iff.2 List.nodup_range
  have hπm : ∀ j ∈ π, j < 2 * L := fun j hj => List.mem_range.1 (hπ.subset hj)
  have hsec : ∀ j < 2 * L, (secsOf Q j).flatten = keptTxn K L f j := by
    intro j hj
    rw [secsOf_append, secsOf_cons, secsOf_map hln, secsOf_cons]
    by_cases h0 : j = 0
    · subst h0
      have h0l : 0 ∉ l := fun h => by
        have := hlm 0 h
        omega
      simp [keptTxn, secsOf, h0l]
    · rw [ite_eq_right (Ne.symm h0), ite_eq_right (Ne.symm h0), ite_eq_left (by
        rw [hl, List.mem_range'_1]
        omega)]
      simp [secsOf]
  -- the final stores
  have hstore : ∀ ℓ < L, sweep (keptTxn K L f) l (update .init 0 (.app 0 0 [])) (f ℓ) =
      sweep (keptTxn K L f) π .init (f ℓ) := by
    intro ℓ hℓ
    have h₁ := h (f ℓ)
    rw [(run_spec _).1, (run_spec _).1, serial_flat] at h₁
    have e₂ : flat (π.map fun t => (t, (secsOf Q t).flatten)) =
        flat (π.map fun t => (t, keptTxn K L f t)) := by
      congr 1
      exact List.map_congr_left fun j hj => by rw [hsec j (hπm j hj)]
    have e₁ : flat Q = [(0, 0, true)] ++ (flat (l.map fun j => (j, keptTxn K L f j)) ++
        [(0, 4 * L, true)]) := by
      simp [Q, flat]
    rw [e₂, e₁] at h₁
    unfold run at h₁
    rw [(foldl_flat (T := keptTxn K L f) (s := RunState.init) hπn fun _ _ => ⟨rfl, rfl⟩).1,
      List.foldl_append, List.foldl_append] at h₁
    simp only [List.foldl_cons, List.foldl_nil] at h₁
    have h₂ := (foldl_flat (T := keptTxn K L f) (s := RunState.init.step (0, 0, true)) hln
      fun j hj => by
        have : j ≠ 0 := by have := hlm j hj; omega
        simp [RunState.step, update_of_ne this, RunState.init]).1
    have hfne : f ℓ ≠ 4 * L := by have := hf ℓ hℓ; omega
    have hstep : ∀ s : RunState, (s.step (0, 4 * L, true)).store (f ℓ) = s.store (f ℓ) :=
      fun s => by simp [RunState.step, update_of_ne hfne]
    rw [hstep, h₂] at h₁
    exact h₁
  -- in the serial order the transactions come in the order of the path
  have horder : ∀ ℓ < L, π.idxOf (2 * ℓ) < π.idxOf (2 * ℓ + 1) ∧
      (ℓ + 1 < L → π.idxOf (2 * ℓ + 1) < π.idxOf (2 * (ℓ + 1))) ∧
        (ℓ + 1 = L → π.idxOf (2 * ℓ + 1) < π.idxOf 0) := by
    intro ℓ hℓ
    obtain ⟨α, β, hαβ⟩ := List.append_of_mem (hπ.symm.subset (List.mem_range.2
      (show 2 * ℓ + 1 < 2 * L by omega)))
    have hαβn := hπn
    rw [hαβ, List.nodup_append, List.nodup_cons] at hαβn
    obtain ⟨hαn, ⟨hjβ, hβn⟩, hdis⟩ := hαβn
    have hsplit : l = List.range' 1 (2 * ℓ) ++ (2 * ℓ + 1) :: List.range' (2 * ℓ + 2)
        (2 * L - 2 * ℓ - 2) := by
      have e : 2 * L - 1 = 2 * ℓ + (1 + (2 * L - 2 * ℓ - 2)) := by omega
      rw [hl, e, ← List.range'_append_1, ← List.range'_append_1]
      simp only [List.range'_one, List.singleton_append]
      congr 2
      · omega
      · congr 1
        omega
    have h₁ := hstore ℓ hℓ
    rw [hαβ, hsplit, sweep_path hK hf hk hℓ (fun j hj => by
      rw [List.mem_range'_1] at hj
      omega), sweep_path hK hf hk hℓ (fun j hj => ⟨hπm j (by rw [hαβ]; simp [hj]), fun e =>
        hjβ (e ▸ hj)⟩)] at h₁
    simp only [Value.app.injEq, true_and, List.cons.injEq, and_true] at h₁
    obtain ⟨h₂, h₃⟩ := h₁
    have hα : ∀ j ∈ α, j < 2 * L := fun j hj => hπm j (by rw [hαβ]; simp [hj])
    have idx_lt : ∀ i ∈ α, π.idxOf i < π.idxOf (2 * ℓ + 1) := by
      intro i hi
      have hjα : 2 * ℓ + 1 ∉ α := fun hj => hdis _ hj _ (by simp) rfl
      rw [hαβ, List.idxOf_append_of_mem hi, List.idxOf_append_of_notMem hjα, List.idxOf_cons_self]
      have := List.idxOf_lt_length_iff.2 hi
      omega
    have lt_idx : ∀ i ∉ α, i ≠ 2 * ℓ + 1 → π.idxOf (2 * ℓ + 1) < π.idxOf i := by
      intro i hi hne
      have hjα : 2 * ℓ + 1 ∉ α := fun hj => hdis _ hj _ (by simp) rfl
      rw [hαβ, List.idxOf_append_of_notMem hi, List.idxOf_append_of_notMem hjα,
        List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hne)]
      omega
    -- entity `4 (ℓ + 1)` is not yet written when it is read
    have hnot : ∀ j ∈ α, (4 * (ℓ + 1), true) ∉ keptTxn K L f j := by
      intro j hj hm
      obtain ⟨t, i, q, e⟩ := sweep_of_mem (T := keptTxn K L f) (s := Value.init) ⟨j, hj, hm⟩
      rw [e, sweep_of_not_mem, update_of_ne (by omega)] at h₃
      · cases h₃
      · intro i hi hm
        rw [List.mem_range'_1] at hi
        rw [mem_keptTxn_zero hK hf (by omega) (by omega)] at hm
        omega
    refine ⟨?_, fun hlt => ?_, fun heq => ?_⟩
    · refine idx_lt _ ?_
      by_contra hcon
      rw [sweep_of_not_mem (s := Value.init)] at h₂
      · have : ∃ t i q, sweep (keptTxn K L f) (List.range' 1 (2 * ℓ))
            (update Value.init 0 (Value.app 0 0 [])) (4 * ℓ) = .app t i q := by
          by_cases h0 : ℓ = 0
          · subst h0
            exact ⟨0, 0, [], by simp [sweep]⟩
          · refine sweep_of_mem ⟨2 * ℓ, ?_, ?_⟩
            · rw [List.mem_range'_1]
              omega
            · rw [mem_keptTxn_zero hK hf (by omega) (by omega)]
              omega
        obtain ⟨t, i, q, e⟩ := this
        rw [e] at h₂
        cases h₂
      · intro j hj hm
        rw [mem_keptTxn_zero hK hf (hα j hj) (by omega)] at hm
        rcases hm with ⟨rfl, -⟩ | ⟨-, hm⟩
        · exact hcon hj
        · omega
    · refine lt_idx _ (fun hj => hnot _ hj ?_) (by omega)
      rw [mem_keptTxn_zero hK hf (hα _ hj) (by omega)]
      omega
    · refine lt_idx _ (fun hj => hnot _ hj ?_) (by omega)
      rw [mem_keptTxn_zero hK hf (hα _ hj) (by omega)]
      omega
  have hmono : ∀ ℓ < L, π.idxOf 0 ≤ π.idxOf (2 * ℓ) := by
    intro ℓ
    induction ℓ with
    | zero => exact fun _ => le_rfl
    | succ ℓ ih =>
      intro hℓ
      have h₁ := ih (by omega)
      have h₂ := horder ℓ (by omega)
      have h₃ := h₂.2.1 hℓ
      omega
  have h₁ := hmono (L - 1) (by omega)
  have h₂ := horder (L - 1) (by omega)
  have h₃ := h₂.2.2 (by omega)
  omega

end Path

/-! ### When the schedule of the reduction is produced by a safe policy -/

private theorem txnOK_iff {T : List Act} :
    TxnOK T ↔ T.Pairwise fun a b => a.2 = true → b.1 ≠ a.1 := by
  rw [List.pairwise_iff_getElem]
  exact ⟨fun h i j hi hj hij => h ⟨i, hi⟩ ⟨j, hj⟩ hij, fun h i j hij => h i j i.2 j.2 hij⟩

private theorem txnOK_block {K : ℕ → List ℕ} (hK : Kills K) (u : ℕ) : TxnOK (block K u) := by
  rw [txnOK_iff]
  unfold block
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (hK.nodup u).imp fun h _ e => h e.symm
  · split_ifs <;> simp
  · intro a ha b hb _ e
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
    have h₁ := hK.node hv
    have h₂ := hK.low hv
    rcases List.mem_append.1 hb with hb | hb
    · split_ifs at hb
      · simp at hb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> dsimp only at e <;> omega
    · rw [List.mem_singleton] at hb
      subst hb
      dsimp only at e
      omega

section Pieces

variable {K : ℕ → List ℕ} {L : ℕ}

private theorem txn_pieces {t : ℕ} (ht : t < 4 * L) :
    txn (flat (pieces K L)) t = (secs K L t).flatten := by
  rw [txn_flat, secsOf_pieces, ite_eq_left (.inl ht)]

private theorem getLast?_secs (t : ℕ) : (secs K L t).flatten.getLast? =
    some (if t = 0 then 4 * L else t, true) := by
  unfold secs block
  split_ifs <;> simp

private theorem wellFormed_pieces (hK : Kills K) (hL : 0 < L) :
    WellFormed (4 * L, flat (pieces K L)) := by
  refine ⟨fun a ha => ?_, ?_, fun t ht => ?_⟩
  · obtain ⟨q, hq, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    simp only [pieces, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_range'_1, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | ⟨u, hu, rfl⟩ | rfl <;> dsimp only <;> omega
  · refine List.Nodup.map_on (fun i hi j hj h => ?_) List.nodup_range
    rw [List.mem_range] at hi hj
    dsimp only at hi hj h
    rw [txn_pieces hi, txn_pieces hj] at h
    have := congrArg List.getLast? h
    rw [getLast?_secs, getLast?_secs, Option.some.injEq, Prod.mk.injEq] at this
    split_ifs at this <;> omega
  · dsimp only at ht ⊢
    rw [txn_pieces ht]
    unfold secs
    split_ifs
    · rw [txnOK_iff]
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.singleton_append,
        List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, List.Pairwise.nil, and_true]
      omega
    · simpa using txnOK_block hK t

private theorem flat_project (inv : ℕ → Option ℕ) (Q : List (ℕ × List Act)) :
    ((flat Q).filterMap fun a => (inv a.1).map fun j => (j, a.2)) =
      flat (Q.filterMap fun q => (inv q.1).map fun j => (j, q.2)) := by
  induction Q with
  | nil => rfl
  | cons q Q ih =>
    have e : flat (q :: Q) = (q.2.map fun a => (q.1, a.1, a.2)) ++ flat Q := rfl
    rw [e, List.filterMap_append, ih, List.filterMap_map]
    cases h : inv q.1 with
    | none =>
      rw [List.filterMap_cons_none (by simp [h])]
      simp [h]
    | some j =>
      rw [List.filterMap_cons_some (b := (j, q.2)) (by simp [h])]
      have e' : flat ((j, q.2) :: Q.filterMap fun q => (inv q.1).map fun j => (j, q.2)) =
          (q.2.map fun a => (j, a.1, a.2)) ++
            flat (Q.filterMap fun q => (inv q.1).map fun j => (j, q.2)) := rfl
      rw [e']
      congr 1
      simp [h]

private theorem feasible_iff (hK : Kills K) (hL : 0 < L) :
    ScheduleNotOutputBySafeLockingPolicyFeasible (4 * L, flat (pieces K L)) ↔
      ∃ f : ℕ → ℕ, (∀ ℓ < L, f ℓ % 4 ≠ 0 ∧ f ℓ / 4 = ℓ) ∧ ∀ ℓ < L, ∀ ℓ' < L, f ℓ ∉ K (f ℓ') := by
  constructor
  · intro h
    by_contra hf
    exact h Unit Unit _ (policy K L) (isLockingPolicy_policy K L) (produces_policy K hL)
      (isSSRSafe_policy hK hf)
  · rintro ⟨f, hf, hk⟩ LV M compat P - ⟨Ls, hlen, hmem, σ, hσ, hdel⟩ hsafe
    dsimp only at hlen hmem hdel
    have hlt : ∀ j < 2 * L, kept f j < 4 * L := fun j hj => by
      have := (kept_div hf hj).1
      omega
    have hinv : ∀ t t' j, place f L t = some j → place f L t' = some j → t = t' := by
      intro t t' j h h'
      rw [place_eq_some hf] at h h'
      exact h.2.symm.trans h'.2
    obtain ⟨-, hnd, hok⟩ := wellFormed_pieces hK hL
    dsimp only at hnd hok
    set S := flat (pieces K L)
    set Ts := (List.range (2 * L)).map fun j => txn S (kept f j) with hTs
    set Ls' := (List.range (2 * L)).map fun j => Ls.getD (kept f j) [] with hLs'
    have hTl : Ts.length = 2 * L := by simp [hTs]
    have hTg : ∀ j < 2 * L, Ts.getD j [] = txn S (kept f j) := fun j hj => by
      simp [hTs, List.getD_eq_getElem?_getD, List.getElem?_range hj]
    have hLg : ∀ j < 2 * L, Ls'.getD j [] = Ls.getD (kept f j) [] := fun j hj => by
      simp [hLs', List.getD_eq_getElem?_getD, List.getElem?_range hj]
    have hLg' : ∀ j, ¬ j < 2 * L → Ls'.getD j [] = [] := fun j hj => by
      rw [List.getD_eq_default _ _ (by simp [hLs']; omega)]
    have hleg := isLegal_iff.1 hσ
    have h₁ : IsLegal compat Ls' (σ.filterMap (place f L)) := by
      rw [isLegal_iff]
      refine legalFor_project hinv (fun t j h => ?_) (fun j h => ?_) hleg
      · rw [place_eq_some hf] at h
        rw [hLg j h.1, h.2]
      · refine hLg' j fun hj => h (kept f j) ?_
        rw [place_eq_some hf]
        exact ⟨hj, rfl⟩
    have h₂ : deleteLocks Ls' (σ.filterMap (place f L)) = flat ((0, [(0, true)]) ::
        ((List.range' 1 (2 * L - 1)).map fun j => (j, keptTxn K L f j)) ++
          [(0, [(4 * L, true)])]) := by
      rw [deleteLocks_eq, strip_project hinv σ (fun t => Ls.getD t []) _ (fun t j h => by
        rw [place_eq_some hf] at h
        rw [hLg j h.1, h.2]), ← deleteLocks_eq, hdel, flat_project]
      have h0 : place f L 0 = some 0 := by
        rw [place_eq_some hf]
        exact ⟨by omega, by simp [kept]⟩
      have hmid : ∀ l : List ℕ, (∀ u ∈ l, u ≠ 0) →
          (l.map fun u => (u, block K u)).filterMap
            (fun q => (place f L q.1).map fun j => (j, q.2)) =
              (l.filterMap (place f L)).map fun j => (j, keptTxn K L f j) := by
        intro l
        induction l with
        | nil => exact fun _ => rfl
        | cons u l ih =>
          intro hl
          have hl' := ih fun v hv => hl v (List.mem_cons_of_mem _ hv)
          cases hu : place f L u with
          | none =>
            rw [List.map_cons, List.filterMap_cons_none (by simp [hu]), List.filterMap_cons_none hu,
              hl']
          | some j =>
            rw [List.map_cons, List.filterMap_cons_some (b := (j, block K u)) (by simp [hu]),
              List.filterMap_cons_some hu, List.map_cons, hl']
            rw [place_eq_some hf] at hu
            congr 2
            have : j ≠ 0 := by
              rintro rfl
              exact hl u (by simp) (by simp [← hu.2, kept])
            rw [keptTxn, ite_eq_right this, hu.2]
      unfold pieces
      rw [List.filterMap_append, List.filterMap_cons_some (b := (0, [(0, true)])) (by simp [h0]),
        hmid _ fun u hu => by rw [List.mem_range'_1] at hu; omega, filterMap_place hf]
      simp [h0]
    refine not_isSerializable_kept hK hL hf hk ?_
    rw [← h₂]
    have h₃ := hsafe Ts ?_ ?_ Ls' (by simp [hLs', hTl]) (fun j hj => ?_) _ h₁
    · rwa [hTl] at h₃
    · refine List.Nodup.map_on (fun i hi j hj h => ?_) List.nodup_range
      rw [List.mem_range] at hi hj
      have := List.inj_on_of_nodup_map hnd (List.mem_range.2 (hlt i hi))
        (List.mem_range.2 (hlt j hj)) h
      rcases Nat.lt_trichotomy i j with hij | hij | hij
      · have := kept_lt hf hij hj
        omega
      · exact hij
      · have := kept_lt hf hij hi
        omega
    · intro T hT
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hT
      exact hok _ (hlt j (List.mem_range.1 hj))
    · rw [hTl] at hj
      rw [hTg j hj, hLg j hj]
      exact hmem _ (hlt j hj)

end Pieces

/-! ### The schedule of a graph -/

-- The entities that transaction `u` writes first, for the edge list `es`. Layer `3 i + c` belongs
-- to edge `i` and color `c`; its reading transactions say that the first end of the edge (the first
-- one) or the second end (the other two) does not have color `c`. Layer `3 |es| + a` belongs to
-- vertex `a`; its reading transactions say that `a` has color `0`, `1` or `2`, and overwrite the
-- transactions of the edge layers that say the opposite.
private def kill (es : List (ℕ × ℕ)) (u : ℕ) : List ℕ :=
  if u % 4 = 0 ∨ u / 4 < 3 * es.length then [] else
    es.zipIdx.flatMap fun p =>
      (if p.1.1 = u / 4 - 3 * es.length then [12 * p.2 + 4 * (u % 4) - 3] else []) ++
        if p.1.2 = u / 4 - 3 * es.length then
          [12 * p.2 + 4 * (u % 4) - 2, 12 * p.2 + 4 * (u % 4) - 1] else []

private theorem mem_kill {es : List (ℕ × ℕ)} {u v : ℕ} : v ∈ kill es u ↔
    (u % 4 ≠ 0 ∧ 3 * es.length ≤ u / 4) ∧ ∃ i e, es[i]? = some e ∧
      (e.1 = u / 4 - 3 * es.length ∧ v = 12 * i + 4 * (u % 4) - 3 ∨
        e.2 = u / 4 - 3 * es.length ∧
          (v = 12 * i + 4 * (u % 4) - 2 ∨ v = 12 * i + 4 * (u % 4) - 1)) := by
  unfold kill
  split_ifs with h
  · simp only [List.not_mem_nil, false_iff, not_and]
    omega
  · have h' : u % 4 ≠ 0 ∧ 3 * es.length ≤ u / 4 := by omega
    simp only [h', ne_eq, not_false_eq_true, and_self, true_and, List.mem_flatMap,
      List.mem_append]
    constructor
    · rintro ⟨⟨e, i⟩, hp, hv⟩
      refine ⟨i, e, by simpa [List.mem_zipIdx_iff_getElem?] using hp, ?_⟩
      dsimp only at hv
      split_ifs at hv <;> simp_all
    · rintro ⟨i, e, hi, hv⟩
      refine ⟨(e, i), by simpa [List.mem_zipIdx_iff_getElem?] using hi, ?_⟩
      dsimp only
      split_ifs <;> simp_all

private theorem kills_kill (es : List (ℕ × ℕ)) : Kills (kill es) := by
  have hi : ∀ {i : ℕ} {e : ℕ × ℕ}, es[i]? = some e → i < es.length := fun h =>
    (List.getElem?_eq_some_iff.1 h).1
  have hlow : ∀ {u v}, v ∈ kill es u → v / 4 < 3 * es.length := by
    intro u v h
    obtain ⟨h₁, i, e, h₂, h₃⟩ := mem_kill.1 h
    have := hi h₂
    omega
  refine ⟨fun {u v} h => ?_, fun {u v} h => ?_, fun {u} h => ?_, fun {u u' v} h h' => ?_,
    fun u => ?_, fun {u v} h => ?_⟩
  · have h₁ := hlow h
    have h₂ := (mem_kill.1 h).1
    omega
  · obtain ⟨h₁, i, e, h₂, h₃⟩ := mem_kill.1 h
    omega
  · unfold kill
    rw [ite_eq_left (.inl h)]
  · obtain ⟨h₁, i, e, h₂, h₃⟩ := mem_kill.1 h
    obtain ⟨h₁', i', e', h₂', h₃'⟩ := mem_kill.1 h'
    obtain rfl : i = i' := by omega
    obtain rfl : e = e' := Option.some.inj (h₂.symm.trans h₂')
    omega
  · unfold kill
    split_ifs with h
    · exact List.nodup_nil
    · rw [List.nodup_flatMap]
      refine ⟨fun p _ => ?_, ?_⟩
      · split_ifs <;> simp <;> omega
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj hij v hv hv'
        simp only [List.getElem_zipIdx, Nat.zero_add, List.mem_append] at hv hv'
        split_ifs at hv hv' <;> simp at hv hv' <;> omega
  · unfold kill
    rw [ite_eq_left (.inr (hlow h))]

-- One reading transaction in every layer, none of which overwrites another one: a coloring.
private theorem exists_path_iff {es : List (ℕ × ℕ)} {N : ℕ} (hN : ∀ e ∈ es, e.1 < N ∧ e.2 < N) :
    (∃ f : ℕ → ℕ, (∀ ℓ < 3 * es.length + N, f ℓ % 4 ≠ 0 ∧ f ℓ / 4 = ℓ) ∧
      ∀ ℓ < 3 * es.length + N, ∀ ℓ' < 3 * es.length + N, f ℓ ∉ kill es (f ℓ')) ↔
        ∃ c : ℕ → Fin 3, ColProper c es := by
  constructor
  · rintro ⟨f, hf, hk⟩
    refine ⟨fun a => Fin.ofNat 3 (f (3 * es.length + a) % 4), fun e he hc => ?_⟩
    obtain ⟨i, hi, hei⟩ := List.getElem_of_mem he
    have h₁ := hf (3 * es.length + e.1) (by have := hN e he; omega)
    have h₂ := hf (3 * es.length + e.2) (by have := hN e he; omega)
    have hc' : f (3 * es.length + e.1) % 4 % 3 = f (3 * es.length + e.2) % 4 % 3 :=
      congrArg Fin.val hc
    set r := f (3 * es.length + e.1) % 4 with hr
    have h₃ := hf (3 * i + (r - 1)) (by omega)
    have hget : es[i]? = some e := by rw [← hei]; exact List.getElem?_eq_getElem hi
    by_cases h1 : f (3 * i + (r - 1)) % 4 = 1
    · refine hk (3 * i + (r - 1)) (by omega) (3 * es.length + e.1)
        (by have := hN e he; omega) (mem_kill.2 ⟨by omega, i, e, hget, .inl ⟨by omega, ?_⟩⟩)
      omega
    · refine hk (3 * i + (r - 1)) (by omega) (3 * es.length + e.2)
        (by have := hN e he; omega) (mem_kill.2 ⟨by omega, i, e, hget, .inr ⟨by omega, ?_⟩⟩)
      omega
  · rintro ⟨c, hc⟩
    refine ⟨fun ℓ => 4 * ℓ + if ℓ < 3 * es.length then
      (if ((c (es.getD (ℓ / 3) (0, 0)).1 : Fin 3) : ℕ) = ℓ % 3 then 2 else 1)
        else (c (ℓ - 3 * es.length) : ℕ) + 1, fun ℓ _ => ?_, fun ℓ _ ℓ' _ h => ?_⟩
    · have := (c (ℓ - 3 * es.length)).isLt
      dsimp only
      split_ifs <;> omega
    · dsimp only at h
      obtain ⟨h₁, i, e, h₂, h₃⟩ := mem_kill.1 h
      have hi := (List.getElem?_eq_some_iff.1 h₂).1
      have hlt := (c (ℓ' - 3 * es.length)).isLt
      have hℓ' : ¬ ℓ' < 3 * es.length := by
        intro hcon
        rw [ite_eq_left hcon] at h₁
        split_ifs at h₁ <;> omega
      rw [ite_eq_right hℓ'] at h₁ h₃
      set a := ℓ' - 3 * es.length with ha
      have hd : (4 * ℓ' + ((c a : ℕ) + 1)) / 4 = ℓ' := by omega
      have hm : (4 * ℓ' + ((c a : ℕ) + 1)) % 4 = c a + 1 := by omega
      rw [hd, hm, ← ha] at h₃
      have hℓ : ℓ < 3 * es.length := by
        by_contra hcon
        rw [ite_eq_right hcon] at h₃
        have := (c (ℓ - 3 * es.length)).isLt
        omega
      rw [ite_eq_left hℓ] at h₃
      have hℓi : ℓ = 3 * i + c a := by
        split_ifs at h₃ <;> omega
      have hget : es.getD (ℓ / 3) (0, 0) = e := by
        rw [show ℓ / 3 = i by omega, List.getD_eq_getElem?_getD, h₂]
        rfl
      rw [hget, show ℓ % 3 = c a by omega] at h₃
      have hp := hc e (List.mem_of_getElem? h₂)
      rcases h₃ with ⟨h₄, h₅⟩ | ⟨h₄, h₅⟩
      · rw [h₄, ite_eq_left rfl] at h₅
        omega
      · have : (c e.1 : ℕ) ≠ c a := fun e' => hp (by rw [h₄]; exact Fin.ext e')
        rw [ite_eq_right this] at h₅
        omega

/-! ### The reduction -/

-- The schedule for the graph `a.2`, with one layer for every vertex below `3 |a.1| + 1`.
private def layers (a : List Bool × GraphColoring.GraphColoringInstance) : ℕ :=
  3 * a.2.2.1.length + (3 * a.1.length + 1)

private def out (a : List Bool × GraphColoring.GraphColoringInstance) :
    MultiversionSerializabilityInstance :=
  (4 * layers a, flat (pieces (kill a.2.2.1) (layers a)))

private theorem dec_out {a : List Bool × GraphColoring.GraphColoringInstance}
    (ha : ∀ e ∈ a.2.2.1, e.1 < 3 * a.1.length + 1 ∧ e.2 < 3 * a.1.length + 1) :
    scheduleNotOutputBySafeLockingPolicyDec (bitEncode (out a)) = true ↔
      ∃ c : ℕ → Fin 3, ColProper c a.2.2.1 := by
  have hL : 0 < layers a := by unfold layers; omega
  unfold scheduleNotOutputBySafeLockingPolicyDec
  rw [bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  rw [and_iff_right (show WellFormed (out a) from wellFormed_pieces (kills_kill _) hL), out,
    feasible_iff (kills_kill _) hL]
  exact exists_path_iff ha

/-! ### Polynomial time -/

private theorem flat_pieces (K : ℕ → List ℕ) (L : ℕ) : flat (pieces K L) =
    (0, 0, true) :: (((List.range (4 * L - 1)).flatMap fun v =>
      (block K (v + 1)).map fun a => (v + 1, a.1, a.2)) ++ [(0, 4 * L, true)]) := by
  have h : List.range' 1 (4 * L - 1) = (List.range (4 * L - 1)).map fun v => v + 1 := by
    rw [List.range'_eq_map_range]
    exact List.map_congr_left fun v _ => Nat.add_comm 1 v
  unfold pieces flat
  rw [h]
  simp [List.flatMap_map]

section Poly

variable {α : Type} [MetaMathlibExt.BitstringEncoding α]

private theorem polyMulAdd (c d : ℕ) {f : α → ℕ} (hf : PolyRaw f) : PolyRaw fun a => c * f a + d :=
  PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const c) hf) (PolyRaw.const d)

private theorem polyEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) :=
  PolyRaw.comp (g := fun p : ℕ × ℕ => decide (p.1 = p.2)) (PolyRaw.pair hf hg) PolyRaw.natEq

private theorem polyLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) :=
  PolyRaw.comp (g := fun p : ℕ × ℕ => decide (p.1 < p.2)) (PolyRaw.pair hf hg) PolyRaw.natLt

private theorem polyMod {f : α → ℕ} (hf : PolyRaw f) : PolyRaw fun a => f a % 4 :=
  (PolyRaw.natSub hf (PolyRaw.natMul (PolyRaw.const 4)
    (PolyRaw.natDiv hf (PolyRaw.const 4)))).congr fun a => by omega

private theorem polyKill {es : α → List (ℕ × ℕ)} {u : α → ℕ} (hes : PolyRaw es) (hu : PolyRaw u) :
    PolyRaw fun a => kill (es a) (u a) := by
  have hr := polyMod hu
  have hq := PolyRaw.natDiv hu (PolyRaw.const 4)
  have hm : PolyRaw fun a => 3 * (es a).length :=
    PolyRaw.natMul (PolyRaw.const 3) (PolyRaw.comp hes PolyRaw.length)
  have hv : PolyRaw fun p : α × ((ℕ × ℕ) × ℕ) => u p.1 / 4 - 3 * (es p.1).length :=
    PolyRaw.comp PolyRaw.fst (PolyRaw.natSub hq hm)
  have hn : ∀ d, PolyRaw fun p : α × ((ℕ × ℕ) × ℕ) => 12 * p.2.2 + 4 * (u p.1 % 4) - d :=
    fun d => PolyRaw.natSub (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 12)
      (PolyRaw.comp PolyRaw.snd PolyRaw.snd)) (PolyRaw.natMul (PolyRaw.const 4)
        (PolyRaw.comp PolyRaw.fst hr))) (PolyRaw.const d)
  have he₁ : PolyRaw fun p : α × ((ℕ × ℕ) × ℕ) => p.2.1.1 :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.fst
  have he₂ : PolyRaw fun p : α × ((ℕ × ℕ) × ℕ) => p.2.1.2 :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.snd
  have hbody := PolyRaw.append
    (PolyRaw.ite (polyEq he₁ hv) (PolyRaw.singleton (hn 3)) PolyRaw.nil)
    (PolyRaw.ite (polyEq he₂ hv) (PolyRaw.cons (hn 2) (PolyRaw.singleton (hn 1))) PolyRaw.nil)
  exact (PolyRaw.ite (PolyRaw.boolOp (· || ·) (polyEq hr (PolyRaw.const 0)) (polyLt hq hm))
    PolyRaw.nil (PolyRaw.listFlatMapIdx (h := es) (f := fun a p =>
      (if decide (p.1.1 = u a / 4 - 3 * (es a).length) then [12 * p.2 + 4 * (u a % 4) - 3]
        else []) ++ if decide (p.1.2 = u a / 4 - 3 * (es a).length) then
          [12 * p.2 + 4 * (u a % 4) - 2, 12 * p.2 + 4 * (u a % 4) - 1] else [])
            hes hbody)).congr fun a => by
    simp only [kill, Bool.or_eq_true, decide_eq_true_eq]

private theorem polyBlock {K : α → ℕ → List ℕ} {u : α → ℕ} (hK : PolyRaw fun a => K a (u a))
    (hu : PolyRaw u) :
    PolyRaw fun a => (block (K a) (u a)).map fun b => (u a, b.1, b.2) := by
  have hq := PolyRaw.natDiv hu (PolyRaw.const 4)
  have act : ∀ {f : α → ℕ} (w : Bool), PolyRaw f → PolyRaw fun a => (u a, f a, w) :=
    fun w hf => PolyRaw.pair hu (PolyRaw.pair hf (PolyRaw.const w))
  have h₁ : PolyRaw fun a => (K a (u a)).map fun v => (u a, v, true) :=
    PolyRaw.listMap (h := fun a => K a (u a)) (f := fun a v => (u a, v, true)) hK
      (PolyRaw.pair (PolyRaw.comp PolyRaw.fst hu) (PolyRaw.pair PolyRaw.snd (PolyRaw.const true)))
  have h₂ := PolyRaw.ite (polyEq (polyMod hu) (PolyRaw.const 0)) PolyRaw.nil
    (PolyRaw.cons (act false (polyMulAdd 4 0 hq)) (PolyRaw.singleton (act false
      (polyMulAdd 4 4 hq))))
  refine (PolyRaw.append h₁ (PolyRaw.append h₂ (PolyRaw.singleton (act true hu)))).congr
    fun a => ?_
  unfold block
  by_cases h : u a % 4 = 0 <;> simp [h, Function.comp_def]

end Poly

private theorem polyOut : PolyRaw out := by
  have hes : PolyRaw fun a : List Bool × GraphColoring.GraphColoringInstance => a.2.2.1 :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd) PolyRaw.fst
  have hL : PolyRaw layers := PolyRaw.natAdd
    (PolyRaw.natMul (PolyRaw.const 3) (PolyRaw.comp hes PolyRaw.length))
      (polyMulAdd 3 1 (PolyRaw.comp PolyRaw.fst PolyRaw.length))
  have h4 : PolyRaw fun a => 4 * layers a := PolyRaw.natMul (PolyRaw.const 4) hL
  have hrange : PolyRaw fun a => List.range (4 * layers a - 1) := by
    refine PolyRaw.range (PolyRaw.natSub h4 (PolyRaw.const 1))
      (Polynomial.C 12 * Polynomial.X + Polynomial.C 3) fun a => ?_
    have h₁ := PolyRaw.length_le_encode_list a.1
    have h₂ := PolyRaw.length_le_encode_list a.2.2.1
    have h₃ : (bitEncode a).length = 2 * (bitEncode a.1).length + 1 +
        (2 * (bitEncode a.2.1).length + 1 + (2 * (bitEncode a.2.2.1).length + 1 +
          (bitEncode a.2.2.2).length)) := by
      rw [PolyRaw.encode_prod, PolyRaw.encode_prod a.2, PolyRaw.encode_prod a.2.2]
      simp only [List.length_append, length_delimit]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    unfold layers
    omega
  have hu : PolyRaw fun p : (List Bool × GraphColoring.GraphColoringInstance) × ℕ => p.2 + 1 :=
    PolyRaw.comp PolyRaw.snd PolyRaw.succ
  have hmid := PolyRaw.listFlatMap (h := fun a => List.range (4 * layers a - 1))
    (f := fun a v => (block (kill a.2.2.1) (v + 1)).map fun b => (v + 1, b.1, b.2)) hrange
      (polyBlock (K := fun p : (List Bool × GraphColoring.GraphColoringInstance) × ℕ =>
        kill p.1.2.2.1) (polyKill (es := fun p => p.1.2.2.1) (PolyRaw.comp
          (g := fun a : List Bool × GraphColoring.GraphColoringInstance => a.2.2.1)
            PolyRaw.fst hes) hu) hu)
  refine (PolyRaw.pair h4 (PolyRaw.cons (PolyRaw.const (0, 0, true)) (PolyRaw.append hmid
    (PolyRaw.singleton (PolyRaw.pair (PolyRaw.const 0) (PolyRaw.pair h4
      (PolyRaw.const true))))))).congr fun a => ?_
  rw [out, flat_pieces]

/-- **SAT reduces to SCHEDULE NOT OUTPUT BY ANY SAFE LOCKING POLICY.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Yannakakis (1984), Corollary 4 and Theorem 6; Johnson
(1983), comments to [6]. -/
public theorem satDec_polyManyOneRed_scheduleNotOutputBySafeLockingPolicy :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec scheduleNotOutputBySafeLockingPolicyDec := by
  obtain ⟨G, hG, hGe⟩ := polyOut
  have hpad : IsPolyTime fun y : List Bool => delimit (bitEncode y) ++ convF y :=
    FrameLoop.polyPack MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode isPolyTime_convF
  refine ⟨fun x => G (delimit (bitEncode (reduceCol x)) ++ convF (reduceCol x)),
    (isPolyTime_reduceCol.comp hpad).comp hG, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hw := (wellFormed_target hr).2
  have hlen : ∀ l : List (ℕ × ℕ), n + 3 * l.length ≤ 3 * (encodeE n l).length := fun l => by
    induction l <;> simp [encodeE] at * <;> omega
  dsimp only
  rw [satDec_eq_col3Dec_reduceCol, hx, convF_encodeE, ← PolyRaw.encode_pair, hGe,
    Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr, dec_out, ← colorable_target_iff hb]
  · exact colorable_iff_exists_colProper fun e he =>
      ⟨(hw e he).1, (hw e he).2.1, (hw e he).2.2.1⟩
  · intro e he
    have h₁ : e.1 < n + 3 * es.length := (hw e he).1
    have h₂ : e.2 < n + 3 * es.length := (hw e he).2.1
    have := hlen es
    dsimp only
    omega

end MetaMathlibExt.Complexity.NPComplete.ScheduleNotOutputBySafeLockingPolicy
