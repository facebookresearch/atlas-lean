/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SAT reduces to three-processor job-shop scheduling with three jobs

The reduction is from PARTITION. For natural numbers `a₁, …, aₙ` with sum `S`, put `b = S + 1`.
Writing `(l, p)` for a task of length `l` on processor `p`, the instance has the three jobs

* `(2 * b, 3)`, followed by `(2 * b + 2 * aᵢ, 1), (2 * b, 3)` for `i = 1, …, n`;
* `(b, 3), (2 * b, 1)`, followed by `(2 * b, 3), (b, 1), (6 * b, 3), (2 * b, 1)` for each `i`;
* `(7 * b, 2), (b, 1), (2 * b, 2), (b, 1)` for each `i`, followed by `(3 * b, 2)`,

and the deadline `11 * b * n + 4 * b - 1`. It has a job-shop schedule meeting the deadline exactly
when some sublist of `a₁, …, aₙ` has twice its sum equal to `S`. Bit strings that do not decode to
a list of natural numbers are sent to a malformed instance.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobs

open JobShopScheduling

/-! ### Schedules as lists of timed operations -/

/-- An operation `(s, l, p)` runs on processor `p` from time `s` to time `s + l`. -/
private abbrev Op := ℕ × ℕ × ℕ

/-- The operation `x` ends no later than `y` starts. -/
private abbrev Before (x y : Op) : Prop := x.1 + x.2.1 ≤ y.1

/-- Operations of `S` and `T` on the same processor do not overlap. -/
private def Apart (S T : List Op) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, x.2.2 = y.2.2 → Before x y ∨ Before y x

/-- The operations of a list run one after another between the times `t` and `D`. -/
private def Runs (D : ℕ) : ℕ → List Op → Prop
  | t, [] => t ≤ D
  | t, (s, l, _) :: T => t ≤ s ∧ Runs D (s + l) T

private theorem Apart.drop {S T : List Op} (h : Apart S T) (m n : ℕ) :
    Apart (S.drop m) (T.drop n) :=
  fun x hx y hy => h x (List.mem_of_mem_drop hx) y (List.mem_of_mem_drop hy)

private theorem Runs.mono {D t t' : ℕ} {T : List Op} (h : Runs D t T) (ht : t' ≤ t) :
    Runs D t' T := by
  cases T with
  | nil => exact ht.trans h
  | cons x T => exact ⟨ht.trans h.1, h.2⟩

private theorem Runs.spec {D t : ℕ} {T : List Op} (h : Runs D t T) :
    t ≤ D ∧ T.Pairwise Before ∧ ∀ x ∈ T, t ≤ x.1 ∧ x.1 + x.2.1 ≤ D := by
  induction T generalizing t with
  | nil => exact ⟨h, .nil, by simp⟩
  | cons x T ih =>
    obtain ⟨hD, hp, hm⟩ := ih h.2
    have := h.1
    refine ⟨by omega, .cons (fun y hy => (hm y hy).1) hp, List.forall_mem_cons.mpr
      ⟨⟨h.1, hD⟩, fun y hy => ?_⟩⟩
    have := hm y hy
    omega

private theorem Runs.sum_le {D t : ℕ} {T : List Op} (h : Runs D t T) :
    t + ((T.map Prod.snd).map Prod.fst).sum ≤ D := by
  induction T generalizing t with
  | nil => exact h
  | cons x T ih =>
    obtain ⟨s, l, p⟩ := x
    obtain ⟨h, hT⟩ := h
    have := ih hT
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem runs_ofFn {D n : ℕ} {f : Fin n → Op} {t : ℕ} (hD : n = 0 → t ≤ D)
    (ht : ∀ k : Fin n, k.1 = 0 → t ≤ (f k).1)
    (hprec : ∀ k l : Fin n, l.1 = k.1 + 1 → Before (f k) (f l))
    (hend : ∀ k : Fin n, k.1 + 1 = n → (f k).1 + (f k).2.1 ≤ D) : Runs D t (List.ofFn f) := by
  induction n generalizing t with
  | zero => exact hD rfl
  | succ n ih =>
    rw [List.ofFn_succ]
    exact ⟨ht 0 rfl, ih (fun h => hend 0 (by simp [h])) (fun k h => hprec 0 k.succ (by simp [h]))
      (fun k l h => hprec _ _ (by simp [h])) fun k h => hend _ (by simp [h])⟩

/-- If every task has positive length, then a schedule meeting the deadline is the same as a list
of operations for each job, those of one job in order and those of different jobs apart. -/
private theorem feasible_iff {m D : ℕ} {jobs : List (List (ℕ × ℕ))}
    (hpos : ∀ job ∈ jobs, ∀ t ∈ job, 0 < t.1) :
    JobShopSchedulingFeasible (m, jobs, D) ↔
      ∃ Ts : List (List Op), Ts.map (List.map Prod.snd) = jobs ∧ (∀ T ∈ Ts, Runs D 0 T) ∧
        Ts.Pairwise Apart := by
  constructor
  · rintro ⟨σ, hinj, hsep, hprec, hend⟩
    let op (j : Fin jobs.length) (k : Fin (jobs.get j).length) : Op :=
      (σ ⟨j, k⟩, (jobs.get j).get k)
    refine ⟨List.ofFn fun j => List.ofFn (op j), ?_, ?_, ?_⟩
    · have h (j : Fin jobs.length) : (List.ofFn (op j)).map Prod.snd = jobs.get j := by
        rw [List.map_ofFn]
        exact List.ofFn_get _
      rw [List.map_ofFn, funext (f := List.map Prod.snd ∘ _) h]
      exact List.ofFn_get _
    · intro T hT
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hT
      exact runs_ofFn (fun _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) (hprec j) (hend j)
    · refine List.pairwise_ofFn.mpr fun j j' hj x hx y hy hp => ?_
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
      obtain ⟨k', rfl⟩ := List.mem_ofFn.mp hy
      rcases lt_trichotomy (σ ⟨j, k⟩) (σ ⟨j', k'⟩) with h | h | h
      · exact .inl (hsep ⟨j', k'⟩ ⟨j, k⟩ hp.symm h)
      · exact absurd (congrArg Sigma.fst (hinj ⟨j, k⟩ ⟨j', k'⟩ hp h)) hj.ne
      · exact .inr (hsep ⟨j, k⟩ ⟨j', k'⟩ hp h)
  · rintro ⟨Ts, rfl, hr, ha⟩
    let i : JobShopSchedulingInstance := (m, Ts.map (List.map Prod.snd), D)
    have h₁ (t : Task i) : t.1.1 < Ts.length := by simpa [i] using t.1.2
    have h₂ (t : Task i) : t.2.1 < (Ts[t.1.1]'(h₁ t)).length := by simpa [i] using t.2.2
    let op (t : Task i) : Op := (Ts[t.1.1]'(h₁ t))[t.2.1]'(h₂ t)
    have hop (t : Task i) : (i.2.1.get t.1).get t.2 = (op t).2 := by simp [op, i]
    have hlen (t : Task i) : taskLength i t = (op t).2.1 := congrArg Prod.fst (hop t)
    have hproc (t : Task i) : taskProcessor i t = (op t).2.2 := congrArg Prod.snd (hop t)
    have hlt (t : Task i) : 0 < (op t).2.1 :=
      hlen t ▸ hpos _ (List.get_mem _ t.1) _ (List.get_mem _ t.2)
    have run (t : Task i) := (hr _ (List.getElem_mem (h₁ t))).spec.2
    have order (j) (k k' : Fin (i.2.1.get j).length) (h : k.1 < k'.1) :
        Before (op ⟨j, k⟩) (op ⟨j, k'⟩) :=
      List.pairwise_iff_getElem.mp (run ⟨j, k⟩).1 _ _ _ _ h
    have apart (t t' : Task i) (h : t.1 < t'.1) :
        (op t).2.2 = (op t').2.2 → Before (op t) (op t') ∨ Before (op t') (op t) :=
      List.pairwise_iff_getElem.mp ha _ _ _ _ h _ (List.getElem_mem _) _ (List.getElem_mem _)
    have disjoint (t t' : Task i) (h : taskProcessor i t = taskProcessor i t') :
        t = t' ∨ Before (op t) (op t') ∨ Before (op t') (op t) := by
      rw [hproc, hproc] at h
      rcases lt_trichotomy t.1 t'.1 with hj | hj | hj
      · exact .inr (apart t t' hj h)
      · obtain ⟨j, k⟩ := t
        obtain ⟨j', k'⟩ := t'
        obtain rfl : j = j' := hj
        rcases lt_trichotomy k k' with hk | rfl | hk
        · exact .inr (.inl (order j k k' hk))
        · exact .inl rfl
        · exact .inr (.inr (order j k' k hk))
      · exact .inr (apart t' t hj h.symm).symm
    refine ⟨fun t => (op t).1, fun t t' hp he => ?_, fun t t' hp he => ?_,
      fun j k k' hk => (hlen _).symm ▸ order j k k' (by omega),
      fun j k _ => (hlen _).symm ▸ ((run ⟨j, k⟩).2 _ (List.getElem_mem (h₂ ⟨j, k⟩))).2⟩
    all_goals
      dsimp only at he
      have := hlt t
      have := hlt t'
      rcases disjoint t t' hp with h | h | h
    · exact h
    · omega
    · omega
    · exact absurd he (h ▸ lt_irrefl _)
    · omega
    · exact (hlen t').symm ▸ h

/-! ### The instance -/

/-- The first job: tasks of length `2 * b + d` on processor 1, one for each `d` in `ds`, alternating
with tasks of length `2 * b` on processor 3, which open and close the job. -/
private def selector (b : ℕ) (ds : List ℕ) : List (ℕ × ℕ) :=
  (2 * b, 3) :: ds.flatMap fun d => [(2 * b + d, 1), (2 * b, 3)]

/-- The second job after its first task, which is `(b, 3)`. -/
private def left (b : ℕ) (ds : List ℕ) : List (ℕ × ℕ) :=
  (2 * b, 1) :: ds.flatMap fun _ => [(2 * b, 3), (b, 1), (6 * b, 3), (2 * b, 1)]

/-- The third job. -/
private def right (b : ℕ) (ds : List ℕ) : List (ℕ × ℕ) :=
  (ds.flatMap fun _ => [(7 * b, 2), (b, 1), (2 * b, 2), (b, 1)]) ++ [(3 * b, 2)]

/-- The three jobs and the deadline. -/
private def shop (b : ℕ) (ds : List ℕ) : JobShopSchedulingInstance :=
  (3, [selector b ds, (b, 3) :: left b ds, right b ds], 11 * b * ds.length + 4 * b - 1)

private theorem shop_tasks {b : ℕ} (hb : 0 < b) (ds : List ℕ) :
    ∀ job ∈ [selector b ds, (b, 3) :: left b ds, right b ds], ∀ t ∈ job,
      0 < t.1 ∧ 1 ≤ t.2 ∧ t.2 ≤ 3 := by
  simp only [selector, left, right, List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl) t ht <;>
    simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil, or_false] at ht
  · rcases ht with rfl | ⟨_, _, rfl | rfl⟩ <;> simp [hb]
  · rcases ht with rfl | rfl | ⟨_, _, rfl | rfl | rfl | rfl⟩ <;> simp [hb]
  · rcases ht with ⟨_, _, rfl | rfl | rfl | rfl⟩ | rfl <;> simp [hb]

private theorem right_processor {b : ℕ} {ds : List ℕ} : ∀ t ∈ right b ds, t.2 ≠ 3 := by
  simp only [right, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (⟨_, _, rfl | rfl | rfl | rfl⟩ | rfl) <;> simp

private theorem left_sum (b : ℕ) (ds : List ℕ) :
    ((left b ds).map Prod.fst).sum = 11 * b * ds.length + 2 * b := by
  induction ds with
  | nil => simp [left]
  | cons d ds ih =>
    simp only [left, List.flatMap_cons, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append, List.length_cons, Nat.mul_add_one, List.map_nil, List.sum_nil] at ih ⊢
    omega

private theorem right_sum (b : ℕ) (ds : List ℕ) :
    ((right b ds).map Prod.fst).sum = 11 * b * ds.length + 3 * b := by
  induction ds with
  | nil => simp [right]
  | cons d ds ih =>
    simp only [right, List.flatMap_cons, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append, List.length_cons, Nat.mul_add_one, List.map_nil, List.sum_nil] at ih ⊢
    omega

private theorem shop_wellFormed {b : ℕ} (hb : 0 < b) (ds : List ℕ) :
    RestrictedWellFormed (shop b ds) := by
  obtain ⟨c₁, c₂, c₃⟩ : (selector b ds).IsChain (fun t t' => t.2 ≠ t'.2) ∧
      (left b ds).IsChain (fun t t' => t.2 ≠ t'.2) ∧
      ((b, 1) :: right b ds).IsChain (fun t t' => t.2 ≠ t'.2) := by
    induction ds with
    | nil => simp [selector, left, right]
    | cons d ds ih => simpa [selector, left, right, List.isChain_cons_cons] using ih
  refine ⟨⟨Nat.succ_pos 2, ?_, fun job hj t ht => (shop_tasks hb ds job hj t ht).2, ?_, ?_⟩,
    rfl, rfl⟩
  · simp [shop, selector, left, right]
  · simp only [shop, List.forall_mem_cons]
    exact ⟨c₁, List.isChain_cons_cons.mpr ⟨by simp, c₂⟩, c₃.tail, by simp⟩
  · change 0 < 11 * b * ds.length + 4 * b - 1
    omega

/-! ### From a schedule to a sublist -/

/-- Let the jobs run between the times `u` (first and second job), `w` (third job) and `D`, where
the second and the third job can wait for at most `S < b` units of time. Then the first job starts
at least `11 * b * ds.length + 2 * b` units of time before `D`, and `ds` has a sublist whose sum
is at most the slack of the second job, the sum of the other entries being at most that of the
third. -/
private theorem extract {b S D : ℕ} (hS : S < b) {ds : List ℕ} : ∀ {u w : ℕ} {T₁ T₂ T₃ : List Op},
    T₁.map Prod.snd = selector b ds → T₂.map Prod.snd = left b ds → T₃.map Prod.snd = right b ds →
    Runs D u T₁ → Runs D u T₂ → Runs D w T₃ → Apart T₁ T₂ → Apart T₁ T₃ →
    D ≤ u + 11 * b * ds.length + 2 * b + S → D ≤ w + 11 * b * ds.length + 3 * b + S →
    (∀ y, Runs D y T₁ → y + 11 * b * ds.length + 2 * b ≤ D) ∧
      ∃ s : List ℕ, s.Sublist ds ∧ u + 11 * b * ds.length + 2 * b + s.sum ≤ D ∧
        w + 11 * b * ds.length + 3 * b + (ds.sum - s.sum) ≤ D := by
  induction ds with
  | nil =>
    intro u w T₁ T₂ T₃ h₁ h₂ h₃ _ r₂ r₃ _ _ _ _
    exact ⟨fun y hy => by simpa [h₁, selector] using hy.sum_le, [], .slnil,
      by simpa [h₂, left] using r₂.sum_le, by simpa [h₃, right] using r₃.sum_le⟩
  | cons d ds ih =>
    intro u w T₁ T₂ T₃ h₁ h₂ h₃ r₁ r₂ r₃ a₁₂ a₁₃ hu hw
    change _ = (2 * b, 3) :: (2 * b + d, 1) :: selector b ds at h₁
    change _ = (2 * b, 1) :: (2 * b, 3) :: (b, 1) :: (6 * b, 3) :: left b ds at h₂
    change _ = (7 * b, 2) :: (b, 1) :: (2 * b, 2) :: (b, 1) :: right b ds at h₃
    simp only [List.map_eq_cons_iff] at h₁ h₂ h₃
    obtain ⟨⟨z, _⟩, _, rfl, rfl, ⟨x, _⟩, T₁, rfl, rfl, h₁⟩ := h₁
    obtain ⟨⟨p₁, _⟩, _, rfl, rfl, ⟨p₂, _⟩, _, rfl, rfl, ⟨p₃, _⟩, _, rfl, rfl, ⟨p₄, _⟩, T₂, rfl,
      rfl, h₂⟩ := h₂
    obtain ⟨⟨q₁, _⟩, _, rfl, rfl, ⟨q₂, _⟩, _, rfl, rfl, ⟨q₃, _⟩, _, rfl, rfl, ⟨q₄, _⟩, T₃, rfl,
      rfl, h₃⟩ := h₃
    obtain ⟨⟨z', _⟩, T, rfl, rfl, -⟩ := List.map_eq_cons_iff.mp h₁
    obtain ⟨hz, hx, hz', r₁⟩ := r₁
    obtain ⟨hp₁, hp₂, hp₃, hp₄, r₂⟩ := r₂
    obtain ⟨hq₁, hq₂, hq₃, hq₄, r₃⟩ := r₃
    have hT₂ := r₂.sum_le
    have hT₃ := r₃.sum_le
    rw [h₂, left_sum] at hT₂
    rw [h₃, right_sum] at hT₃
    simp only [List.length_cons, Nat.mul_add_one] at hu hw ⊢
    have m₁ : z + 2 * b ≤ p₂ ∨ p₂ + 2 * b ≤ z := a₁₂ (z, _, 3) (by simp) (p₂, _, 3) (by simp) rfl
    have m₂ : z + 2 * b ≤ p₄ ∨ p₄ + 6 * b ≤ z := a₁₂ (z, _, 3) (by simp) (p₄, _, 3) (by simp) rfl
    have m₃ : z' + 2 * b ≤ p₄ ∨ p₄ + 6 * b ≤ z' :=
      a₁₂ (z', _, 3) (by simp) (p₄, _, 3) (by simp) rfl
    have m₄ : x + (2 * b + d) ≤ p₁ ∨ p₁ + 2 * b ≤ x :=
      a₁₂ (x, _, 1) (by simp) (p₁, _, 1) (by simp) rfl
    have m₅ : x + (2 * b + d) ≤ p₃ ∨ p₃ + b ≤ x := a₁₂ (x, _, 1) (by simp) (p₃, _, 1) (by simp) rfl
    have m₆ : x + (2 * b + d) ≤ q₂ ∨ q₂ + b ≤ x := a₁₃ (x, _, 1) (by simp) (q₂, _, 1) (by simp) rfl
    have m₇ : x + (2 * b + d) ≤ q₄ ∨ q₄ + b ≤ x := a₁₃ (x, _, 1) (by simp) (q₄, _, 1) (by simp) rfl
    obtain ⟨hy, s, hs, hs₂, hs₃⟩ := ih h₁ h₂ h₃ ⟨by omega, r₁⟩ r₂ r₃
      (a₁₂.drop 2 4) (a₁₃.drop 2 4) (by omega) (by omega)
    have := hy _ ⟨hz', r₁⟩
    refine ⟨fun y hy => by have := hy.1; omega, ?_⟩
    rcases m₅ with m₅ | m₅
    · exact ⟨d :: s, hs.cons_cons d, by simp only [List.sum_cons]; omega,
        by simp only [List.sum_cons]; omega⟩
    · exact ⟨s, hs.cons d, by omega, by simp only [List.sum_cons]; omega⟩

/-! ### From a sublist to a schedule -/

/-- Put the operations for one more number `d` in front of a schedule. The operation of length
`2 * b + d` starts at `x`, and delays the second job by `j` and the third by `k`. -/
private theorem stage {b S D d u w x j k : ℕ} (hS : S < b) {ds : List ℕ} {T₁ T₂ T₃ : List Op}
    (hx : x = u + 2 * b ∧ j = d ∧ k = 0 ∨ x = w + 8 * b ∧ j = 0 ∧ k = d)
    (hj : u + j ≤ w + b + S) (hk : w + b + k ≤ u + S)
    (h₁ : T₁.map Prod.snd = selector b ds) (h₂ : T₂.map Prod.snd = left b ds)
    (h₃ : T₃.map Prod.snd = right b ds)
    (r₁ : Runs D (u + 11 * b + j) T₁) (r₂ : Runs D (u + 11 * b + j) T₂)
    (r₃ : Runs D (w + 11 * b + k) T₃)
    (a₁₂ : Apart T₁ T₂) (a₁₃ : Apart T₁ T₃) (a₂₃ : Apart T₂ T₃) :
    ∃ T₁ T₂ T₃ : List Op, T₁.map Prod.snd = selector b (d :: ds) ∧
      T₂.map Prod.snd = left b (d :: ds) ∧ T₃.map Prod.snd = right b (d :: ds) ∧
      Runs D u T₁ ∧ Runs D u T₂ ∧ Runs D w T₃ ∧ Apart T₁ T₂ ∧ Apart T₁ T₃ ∧ Apart T₂ T₃ := by
  have l₁ := r₁.spec.2.2
  have l₂ := r₂.spec.2.2
  have l₃ := r₃.spec.2.2
  have n₃ (y : Op) (hy : y ∈ T₃) : y.2.2 ≠ 3 :=
    right_processor y.2 (h₃ ▸ List.mem_map_of_mem hy)
  refine ⟨(u, 2 * b, 3) :: (x, 2 * b + d, 1) :: T₁,
    (u, 2 * b, 1) :: (u + 2 * b, 2 * b, 3) :: (u + 4 * b + j, b, 1) ::
      (u + 5 * b + j, 6 * b, 3) :: T₂,
    (w, 7 * b, 2) :: (w + 7 * b, b, 1) :: (w + 8 * b, 2 * b, 2) :: (w + 10 * b + k, b, 1) :: T₃,
    congrArg (_ :: _ :: ·) h₁, congrArg (_ :: _ :: _ :: _ :: ·) h₂,
    congrArg (_ :: _ :: _ :: _ :: ·) h₃, ⟨le_rfl, by omega, r₁.mono (by omega)⟩,
    ⟨le_rfl, le_rfl, by omega, by omega, r₂.mono (by omega)⟩,
    ⟨le_rfl, le_rfl, by omega, by omega, r₃.mono (by omega)⟩, ?_, ?_, ?_⟩ <;>
  intro y hy z hz hp <;> simp only [List.mem_cons] at hy hz
  · rcases hy with rfl | rfl | hy <;> rcases hz with rfl | rfl | rfl | rfl | hz <;>
      first
      | exact a₁₂ _ hy _ hz hp
      | (have := l₂ _ hz; dsimp only [Before]; omega)
      | (have := l₁ _ hy; dsimp only [Before]; omega)
      | (dsimp only [Before] at hp ⊢; omega)
  · rcases hy with rfl | rfl | hy <;> rcases hz with rfl | rfl | rfl | rfl | hz <;>
      first
      | exact a₁₃ _ hy _ hz hp
      | (have := l₃ _ hz; dsimp only [Before]; omega)
      | (have := l₁ _ hy; dsimp only [Before]; omega)
      | (dsimp only [Before] at hp ⊢; omega)
  · rcases hy with rfl | rfl | rfl | rfl | hy <;> rcases hz with rfl | rfl | rfl | rfl | hz <;>
      first
      | exact a₂₃ _ hy _ hz hp
      | exact absurd hp.symm (n₃ _ hz)
      | (have := l₃ _ hz; dsimp only [Before]; omega)
      | (have := l₂ _ hy; dsimp only [Before]; omega)
      | (dsimp only [Before] at hp ⊢; omega)

/-- Conversely, a sublist of `ds` whose sum is at most the slack of the second job, the sum of the
other entries being at most that of the third, gives a schedule. -/
private theorem place {b S D : ℕ} (hS : S < b) {s ds : List ℕ} (h : s.Sublist ds) : ∀ {u w : ℕ},
    u + 11 * b * ds.length + 2 * b + s.sum ≤ D →
    w + 11 * b * ds.length + 3 * b + (ds.sum - s.sum) ≤ D →
    D ≤ u + 11 * b * ds.length + 2 * b + S → D ≤ w + 11 * b * ds.length + 3 * b + S →
    ∃ T₁ T₂ T₃ : List Op, T₁.map Prod.snd = selector b ds ∧ T₂.map Prod.snd = left b ds ∧
      T₃.map Prod.snd = right b ds ∧ Runs D u T₁ ∧ Runs D u T₂ ∧ Runs D w T₃ ∧
      Apart T₁ T₂ ∧ Apart T₁ T₃ ∧ Apart T₂ T₃ := by
  induction h with
  | slnil =>
    intro u w hu hw _ _
    refine ⟨[(u, 2 * b, 3)], [(u, 2 * b, 1)], [(w, 3 * b, 2)], rfl, rfl, rfl, ?_⟩
    simp only [Runs, Apart, List.forall_mem_singleton, List.length_nil, List.sum_nil] at hu hw ⊢
    omega
  | @cons s ds d h ih =>
    intro u w hu hw hu' hw'
    have hle := h.sum_le_sum fun _ _ => Nat.zero_le _
    simp only [List.length_cons, List.sum_cons, Nat.mul_add_one] at hu hw hu' hw'
    obtain ⟨T₁, T₂, T₃, h₁, h₂, h₃, r₁, r₂, r₃, a₁₂, a₁₃, a₂₃⟩ :=
      ih (u := u + 11 * b + 0) (w := w + 11 * b + d) (by omega) (by omega) (by omega) (by omega)
    exact stage hS (.inr ⟨rfl, rfl, rfl⟩) (by omega) (by omega) h₁ h₂ h₃ r₁ r₂ r₃ a₁₂ a₁₃ a₂₃
  | @cons_cons s ds d h ih =>
    intro u w hu hw hu' hw'
    have hle := h.sum_le_sum fun _ _ => Nat.zero_le _
    simp only [List.length_cons, List.sum_cons, Nat.mul_add_one] at hu hw hu' hw'
    obtain ⟨T₁, T₂, T₃, h₁, h₂, h₃, r₁, r₂, r₃, a₁₂, a₁₃, a₂₃⟩ :=
      ih (u := u + 11 * b + d) (w := w + 11 * b + 0) (by omega) (by omega) (by omega) (by omega)
    exact stage hS (.inl ⟨rfl, rfl, rfl⟩) (by omega) (by omega) h₁ h₂ h₃ r₁ r₂ r₃ a₁₂ a₁₃ a₂₃

/-! ### The reduction from PARTITION -/

private theorem shop_feasible_iff {b S : ℕ} {ds : List ℕ} (hb : b = S + 1)
    (hds : ds.sum = 2 * S) :
    JobShopSchedulingFeasible (shop b ds) ↔ ∃ s : List ℕ, s.Sublist ds ∧ s.sum = S := by
  rw [shop, feasible_iff fun job hj t ht => (shop_tasks (by omega) ds job hj t ht).1]
  constructor
  · rintro ⟨Ts, hT, hr, ha⟩
    simp only [List.map_eq_cons_iff, List.map_eq_nil_iff] at hT
    obtain ⟨T₁, _, rfl, h₁, _, _, rfl, ⟨⟨i, _⟩, T₂, rfl, rfl, h₂⟩, T₃, _, rfl, h₃, rfl⟩ := hT
    obtain ⟨r₁, ⟨-, r₂⟩, r₃⟩ : Runs _ 0 T₁ ∧ Runs _ 0 ((i, b, 3) :: T₂) ∧ Runs _ 0 T₃ := by
      simpa using hr
    obtain ⟨⟨a₁₂, a₁₃⟩, -⟩ : (Apart T₁ ((i, b, 3) :: T₂) ∧ Apart T₁ T₃) ∧
        Apart ((i, b, 3) :: T₂) T₃ := by simpa using ha
    have hT₂ := r₂.sum_le
    rw [h₂, left_sum] at hT₂
    replace r₁ : Runs (11 * b * ds.length + 4 * b - 1) (i + b) T₁ := by
      obtain ⟨⟨z, _⟩, T, rfl, rfl, -⟩ := List.map_eq_cons_iff.mp h₁
      have : z + 2 * b ≤ i ∨ i + b ≤ z := a₁₂ (z, _, 3) (by simp) (i, _, 3) (by simp) rfl
      exact ⟨by omega, r₁.2⟩
    obtain ⟨-, s, hs, hu, hw⟩ := extract (S := S) (by omega) h₁ h₂ h₃ r₁ r₂ r₃ (a₁₂.drop 0 1) a₁₃
      (by omega) (by omega)
    exact ⟨s, hs, by omega⟩
  · rintro ⟨s, hs, he⟩
    obtain ⟨T₁, T₂, T₃, h₁, h₂, h₃, r₁, r₂, r₃, a₁₂, a₁₃, a₂₃⟩ :=
      place (b := b) (S := S) (D := 11 * b * ds.length + 4 * b - 1) (by omega) hs (u := b) (w := 0)
        (by omega) (by omega) (by omega) (by omega)
    refine ⟨[T₁, (0, b, 3) :: T₂, T₃], by simp [h₁, h₂, h₃], ?_, ?_⟩
    · simp only [List.forall_mem_cons]
      exact ⟨r₁.mono (Nat.zero_le _), ⟨le_rfl, r₂.mono (by omega)⟩, r₃, by simp⟩
    · have c₁₂ : Apart T₁ ((0, b, 3) :: T₂) := by
        intro x hx y hy hm
        rcases List.mem_cons.mp hy with rfl | hy
        · exact .inr ((Nat.zero_add b).le.trans (r₁.spec.2.2 x hx).1)
        · exact a₁₂ x hx y hy hm
      have c₂₃ : Apart ((0, b, 3) :: T₂) T₃ := by
        intro x hx y hy hm
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd hm.symm (right_processor y.2 (h₃ ▸ List.mem_map_of_mem hy))
        · exact a₂₃ x hx y hy hm
      simp [c₁₂, a₁₃, c₂₃]

/-- The instance for a PARTITION instance: its weights doubled, and `b` one more than their sum. -/
private def fromPartition (as : List ℕ) : JobShopSchedulingInstance :=
  shop (as.sum + 1) (as.map (· * 2))

private theorem fromPartition_feasible_iff (as : List ℕ) :
    JobShopSchedulingFeasible (fromPartition as) ↔ Partition.PartitionFeasible as := by
  rw [Partition.feasible_iff_doubled_sublist]
  exact shop_feasible_iff rfl (by simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2)

/-! ### Polynomial time -/

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open PolyRaw (fst snd pair const cons singleton append listFlatMap natAdd natMul natSub)

private theorem polyShop : PolyRaw fun p : ℕ × List ℕ => shop p.1 p.2 := by
  have mul (c : ℕ) : PolyRaw fun p : ℕ × List ℕ => c * p.1 := natMul (const c) fst
  have task (c k : ℕ) : PolyRaw fun p : ℕ × List ℕ => (c * p.1, k) := pair (mul c) (const k)
  have unit (k : ℕ) : PolyRaw fun p : ℕ × List ℕ => (p.1, k) := pair fst (const k)
  have h₁ : PolyRaw fun p : ℕ × List ℕ => selector p.1 p.2 :=
    cons (task 2 3) (listFlatMap (f := fun p d => [(2 * p.1 + d, 1), (2 * p.1, 3)]) snd
      (cons (pair (natAdd (fst.comp (mul 2)) snd) (const 1)) (singleton (fst.comp (task 2 3)))))
  have h₂ : PolyRaw fun p : ℕ × List ℕ => left p.1 p.2 :=
    cons (task 2 1) (listFlatMap
      (f := fun p _ => [(2 * p.1, 3), (p.1, 1), (6 * p.1, 3), (2 * p.1, 1)]) snd
      (fst.comp (cons (task 2 3) (cons (unit 1) (cons (task 6 3) (singleton (task 2 1)))))))
  have h₃ : PolyRaw fun p : ℕ × List ℕ => right p.1 p.2 :=
    append (listFlatMap (f := fun p _ => [(7 * p.1, 2), (p.1, 1), (2 * p.1, 2), (p.1, 1)]) snd
      (fst.comp (cons (task 7 2) (cons (unit 1) (cons (task 2 2) (singleton (unit 1)))))))
      (singleton (task 3 2))
  exact pair (const 3) (pair (cons h₁ (cons (cons (unit 3) h₂) (singleton h₃)))
    (natSub (natAdd (natMul (mul 11) (snd.comp PolyRaw.length)) (mul 4)) (const 1)))

private theorem polyFromPartition : PolyRaw fromPartition := by
  have h : PolyRaw fun as : List ℕ => (as.sum, as.map (· * 2)) :=
    ⟨_, Partition.MembershipMachine.isPolyTime_reduceToSubsetSum, fun as => by
      rw [Partition.reduceToSubsetSum, bitDecode_bitEncode]
      simp only [Cslib.Complexity.Karp.encodeSS, PolyRaw.encode_pair, PolyRaw.encode_list,
        List.flatMap_def, List.map_map]
      rfl⟩
  exact (h.comp (pair (fst.comp PolyRaw.succ) snd)).comp polyShop

/-- The reduction. Bit strings that are not PARTITION instances go to a malformed instance. -/
private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := List ℕ) x).elim (0, [], 0) fromPartition)

private theorem polyReduce : IsPolyTime reduce :=
  (PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    polyFromPartition _).comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem reduce_correct (x : List Bool) :
    Partition.partitionDec x = threeProcessorJobShopThreeJobsDec (reduce x) := by
  cases hd : bitDecode (α := List ℕ) x with
  | none =>
    simp [Partition.partitionDec, threeProcessorJobShopThreeJobsDec, reduce, hd,
      RestrictedWellFormed]
  | some as =>
    have hw : RestrictedWellFormed (fromPartition as) := shop_wellFormed (Nat.succ_pos _) _
    simp [Partition.partitionDec, threeProcessorJobShopThreeJobsDec, reduce, hd, hw,
      fromPartition_feasible_iff]

/-- **SAT reduces to JOB-SHOP SCHEDULING with `m = 3` processors and three jobs
(`J3|n=3|C_max`).** The reduction is polynomial-time and preserves the decision on every bit
string.

For the underlying NP-hardness result: Sotskov and Shakhlevich (1995); Brucker and Knust's
classification; Garey and Johnson (1979), [SS18] (the parent problem). -/
public theorem satDec_polyManyOneRed_threeProcessorJobShopThreeJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeProcessorJobShopThreeJobsDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobs
