/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeProcessorUnitJobShopDefs
import CSLibExt.Computability.Complexity.ConstructiveSeparation
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Order.Fin.Basic

/-!
# SAT reduces to three-processor unit-time job-shop scheduling

The SAT-to-3-COLOR reduction supplies a graph. Three identical rounds of symbols represent
the colors. Each vertex job visits its start symbol, the symbols of its incident edges,
and its end symbol. Two additional jobs for each vertex use only the start and end symbols.
A singleton job fills the unused color slot for each edge.

Two full-length jobs leave one processor free at each time. Each symbol is encoded by a unit-task
block with zero total weight and positive weight on every nonempty proper prefix. At the end of
any block, all jobs must be at block boundaries. The start and end symbols then force every
vertex job to stay in one round, and the shared edge symbols force different endpoint colors.

The construction emits the canonical bitstring encoding using polynomially bounded loops.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitJobShop

open JobShopScheduling

private theorem strictMono_of_adjacent {m : ℕ} (f : Fin m → ℕ)
    (h : ∀ a b, b.val = a.val + 1 → f a + 1 ≤ f b) : StrictMono f := by
  cases m with
  | zero => exact fun a => Fin.elim0 a
  | succ m => exact Fin.strictMono_iff_lt_succ.mpr fun k => h k.castSucc k.succ rfl

private theorem unit_feasible_iff {i : JobShopSchedulingInstance}
    (unit : ∀ t : Task i, taskLength i t = 1) :
    JobShopSchedulingFeasible i ↔
      ∃ s : Task i → ℕ, Function.Injective (fun t => (taskProcessor i t, s t)) ∧
        (∀ j, StrictMono fun k => s ⟨j, k⟩) ∧ ∀ t, s t < i.2.2 := by
  constructor
  · rintro ⟨s, hdisjoint, -, hstep, hend⟩
    have hmono (j) : StrictMono fun k => s ⟨j, k⟩ :=
      strictMono_of_adjacent _ fun a b hab => by simpa only [unit] using hstep j a b hab
    refine ⟨s, fun a b h => hdisjoint a b (congrArg Prod.fst h) (congrArg Prod.snd h),
      hmono, ?_⟩
    rintro ⟨j, k⟩
    let last : Fin (i.2.1.get j).length := ⟨(i.2.1.get j).length - 1, by
      have := k.isLt
      omega⟩
    have hs := (hmono j).monotone (a := k) (b := last) (by
      change k.val ≤ (i.2.1.get j).length - 1
      have := k.isLt
      omega)
    have hl := hend j last (by
      change (i.2.1.get j).length - 1 + 1 = (i.2.1.get j).length
      have := k.isLt
      omega)
    rw [unit] at hl
    omega
  · rintro ⟨s, hdisjoint, hmono, hdeadline⟩
    refine ⟨s, fun a b hp hs => hdisjoint (Prod.ext hp hs), ?_, ?_, ?_⟩
    · intro a b _ hab
      rw [unit]
      exact hab
    · intro j a b hab
      rw [unit]
      apply hmono j
      change a.val < b.val
      omega
    · intro j k _
      rw [unit]
      exact hdeadline ⟨j, k⟩

/-! ### Jobs given by finite families of processor labels -/

private def instanceOf {n : ℕ} (len : Fin n → ℕ) (proc : ∀ j, Fin (len j) → ℕ)
    (deadline : ℕ) : JobShopSchedulingInstance :=
  (3, List.ofFn fun j => List.ofFn fun k => (1, proc j k), deadline)

private def jobIndex {n : ℕ} {len : Fin n → ℕ} {p : ∀ j, Fin (len j) → ℕ} {D : ℕ} :
    Fin n ≃ Fin (instanceOf len p D).2.1.length :=
  finCongr (by simp [instanceOf])

private theorem job_get {n : ℕ} {len : Fin n → ℕ} {p : ∀ j, Fin (len j) → ℕ} {D : ℕ}
    (j : Fin n) :
    ((instanceOf len p D).2.1.get (jobIndex j)) = List.ofFn fun k => (1, p j k) := by
  change (List.ofFn fun j => List.ofFn fun k => (1, p j k))[j.val] = _
  simp

private def positionIndex {n : ℕ} {len : Fin n → ℕ} {p : ∀ j, Fin (len j) → ℕ} {D : ℕ}
    (j : Fin n) : Fin (len j) ≃ Fin ((instanceOf len p D).2.1.get (jobIndex j)).length :=
  finCongr (by rw [job_get]; simp)

private def taskIndex {n : ℕ} {len : Fin n → ℕ} {p : ∀ j, Fin (len j) → ℕ} {D : ℕ} :
    ((j : Fin n) × Fin (len j)) ≃ Task (instanceOf len p D) :=
  Equiv.sigmaCongr jobIndex positionIndex

private theorem task_index_labels {n : ℕ} {l : Fin n → ℕ} {p : ∀ j, Fin (l j) → ℕ}
    {D : ℕ} (j : Fin n) (k : Fin (l j)) :
    ((instanceOf l p D).2.1.get (jobIndex j)).get (positionIndex j k) = (1, p j k) := by
  have hk : k.val < ((instanceOf l p D).2.1.get (jobIndex j)).length := by
    simpa only [job_get, List.length_ofFn] using k.isLt
  change ((instanceOf l p D).2.1.get (jobIndex j))[k.val]'hk = _
  simp only [job_get, List.getElem_ofFn]

private def Timetable {n : ℕ} (l : Fin n → ℕ) (p : ∀ j, Fin (l j) → ℕ) (D : ℕ) : Prop :=
  ∃ s : ((j : Fin n) × Fin (l j)) → Fin D,
    Function.Injective (fun a => (p a.1 a.2, s a)) ∧ ∀ j, StrictMono fun k => s ⟨j, k⟩

private theorem timetable_iff {n : ℕ} (l : Fin n → ℕ) (p : ∀ j, Fin (l j) → ℕ) (D : ℕ) :
    JobShopSchedulingFeasible (instanceOf l p D) ↔ Timetable l p D := by
  let e : ((j : Fin n) × Fin (l j)) ≃ Task (instanceOf l p D) := taskIndex
  have hp (a) : taskProcessor (instanceOf l p D) (e a) = p a.1 a.2 :=
    congrArg Prod.snd (task_index_labels a.1 a.2)
  rw [unit_feasible_iff (fun a => by
    obtain ⟨b, rfl⟩ := e.surjective a
    exact congrArg Prod.fst (task_index_labels b.1 b.2))]
  constructor
  · rintro ⟨s, hinj, hm, hb⟩
    refine ⟨fun a => ⟨s (e a), hb (e a)⟩, ?_, ?_⟩
    · intro a b he
      apply e.injective
      apply hinj
      exact Prod.ext (by simpa only [hp] using congrArg Prod.fst he)
        (congrArg (fun q : ℕ × Fin D => q.2.val) he)
    · intro j a b hab
      exact hm (jobIndex j) (a := (e ⟨j, a⟩).2) (b := (e ⟨j, b⟩).2) hab
  · rintro ⟨s, hinj, hm⟩
    refine ⟨fun a => (s (e.symm a)).val, ?_, ?_, fun a => (s (e.symm a)).isLt⟩
    · intro a b he
      obtain ⟨a, rfl⟩ := e.surjective a
      obtain ⟨b, rfl⟩ := e.surjective b
      apply congrArg e
      apply hinj
      simp only [e.symm_apply_apply, hp] at he
      exact Prod.ext (congrArg (Prod.fst (α := ℕ) (β := ℕ)) he) (Fin.ext (congrArg Prod.snd he))
    · intro j
      obtain ⟨j, rfl⟩ := (jobIndex (len := l) (p := p) (D := D)).surjective j
      let f : Fin (l j) ≃ Fin ((instanceOf l p D).2.1.get (jobIndex j)).length := positionIndex j
      intro a b hab
      obtain ⟨a, rfl⟩ := f.surjective a
      obtain ⟨b, rfl⟩ := f.surjective b
      change (s (e.symm (e ⟨j, a⟩))).val < (s (e.symm (e ⟨j, b⟩))).val
      rw [e.symm_apply_apply, e.symm_apply_apply]
      exact hm j (a := a) (b := b) hab

/-! ### Two jobs of length equal to the deadline -/

private def clockLength {n : ℕ} (l : Fin n → ℕ) (D : ℕ) : Fin (n + 2) → ℕ :=
  Fin.cases D (Fin.cases D l)

private def clockLabels {n D : ℕ} {l : Fin n → ℕ} (w : Fin D → Fin 3)
    (p : ∀ j, Fin (l j) → Fin 3) : ∀ j, Fin (clockLength l D j) → ℕ :=
  Fin.cases (fun t => (w t + 1 : Fin 3).val + 1)
    (Fin.cases (fun t => (w t + 2 : Fin 3).val + 1) (fun j t => (p j t).val + 1))

private def FitsWord {α : Type} {n D : ℕ} {l : Fin n → ℕ}
    (w : Fin D → α) (p : ∀ j, Fin (l j) → α) : Prop :=
  ∃ s : ((j : Fin n) × Fin (l j)) → Fin D,
    Function.Injective s ∧ (∀ j, StrictMono fun k => s ⟨j, k⟩) ∧
      ∀ a, w (s a) = p a.1 a.2

private theorem timetable_clocks {n D : ℕ} {l : Fin n → ℕ} (w : Fin D → Fin 3)
    (p : ∀ j, Fin (l j) → Fin 3) :
    Timetable (clockLength l D) (clockLabels w p) D ↔ FitsWord w p := by
  have different (a : Fin 3) : a ≠ a + 1 ∧ a ≠ a + 2 ∧ a + 1 ≠ a + 2 := by
    fin_cases a <;> decide
  constructor
  · rintro ⟨s, hinj, hm⟩
    have c₁ (t : Fin D) : s ⟨0, t⟩ = t := (hm 0).apply_eq
    have c₂ (t : Fin D) : s ⟨(0 : Fin (n + 1)).succ, t⟩ = t :=
      (hm (0 : Fin (n + 1)).succ).apply_eq
    let dropClocks (a : (j : Fin n) × Fin (l j)) :
        (j : Fin (n + 2)) × Fin (clockLength l D j) := ⟨a.1.succ.succ, a.2⟩
    have hmatch (a) : w (s (dropClocks a)) = p a.1 a.2 := by
      let t := s (dropClocks a)
      have h₁ : p a.1 a.2 ≠ w t + 1 := by
        intro h
        have he : dropClocks a = ⟨0, t⟩ := hinj (Prod.ext
          (congrArg (fun x : Fin 3 => x.val + 1) h) (c₁ t).symm)
        exact Fin.succ_ne_zero a.1.succ (show a.1.succ.succ = 0 from congrArg Sigma.fst he)
      have h₂ : p a.1 a.2 ≠ w t + 2 := by
        intro h
        have he : dropClocks a = ⟨(0 : Fin (n + 1)).succ, t⟩ := hinj (Prod.ext
          (congrArg (fun x : Fin 3 => x.val + 1) h) (c₂ t).symm)
        have hf : a.1.succ.succ = (0 : Fin (n + 1)).succ := congrArg Sigma.fst he
        exact Fin.succ_ne_zero a.1 (Fin.succ_injective _ hf)
      change w t = p a.1 a.2
      generalize w t = x at *
      generalize p a.1 a.2 = y at *
      fin_cases x <;> fin_cases y <;> simp_all
    refine ⟨s ∘ dropClocks, ?_, fun j => hm j.succ.succ, hmatch⟩
    intro a b hab
    have hp : p a.1 a.2 = p b.1 b.2 := (hmatch a).symm.trans ((congrArg w hab).trans (hmatch b))
    have he : dropClocks a = dropClocks b :=
      hinj (Prod.ext (congrArg (fun x : Fin 3 => x.val + 1) hp) hab)
    rcases a with ⟨j, k⟩
    rcases b with ⟨j', k'⟩
    have hj := Fin.succ_injective _ (Fin.succ_injective _ (congrArg Sigma.fst he))
    subst j'
    apply congrArg (Sigma.mk j)
    exact eq_of_heq (Sigma.mk.inj he).2
  · rintro ⟨s, hinj, hm, hmatch⟩
    let atTime : ∀ j, Fin (clockLength l D j) → Fin D :=
      Fin.cases id (Fin.cases id fun j k => s ⟨j, k⟩)
    refine ⟨fun a => atTime a.1 a.2, ?_, ?_⟩
    · rintro ⟨j, k⟩ ⟨j', k'⟩ h
      have ht := congrArg Prod.snd h
      have hp := congrArg Prod.fst h
      clear h
      cases j using Fin.cases <;> cases j' using Fin.cases
      · exact congrArg (Sigma.mk (0 : Fin (n + 2))) ht
      · rename_i j'
        cases j' using Fin.cases
        · change k = k' at ht
          subst k'
          exact ((different (w k)).2.2 (Fin.ext (by
            change (w k + 1 : Fin 3).val + 1 = (w k + 2 : Fin 3).val + 1 at hp
            omega))).elim
        · rename_i j'
          change k = s ⟨j', k'⟩ at ht
          subst k
          exact ((different (p j' k')).1.symm (Fin.ext (by
            change (w (s ⟨j', k'⟩) + 1 : Fin 3).val + 1 = (p j' k').val + 1 at hp
            simp only [hmatch] at hp
            omega))).elim
      · rename_i j
        cases j using Fin.cases
        · change k = k' at ht
          subst k'
          exact ((different (w k)).2.2.symm (Fin.ext (by
            change (w k + 2 : Fin 3).val + 1 = (w k + 1 : Fin 3).val + 1 at hp
            omega))).elim
        · rename_i j
          change s ⟨j, k⟩ = k' at ht
          subst k'
          exact ((different (p j k)).1 (Fin.ext (by
            change (p j k).val + 1 = (w (s ⟨j, k⟩) + 1 : Fin 3).val + 1 at hp
            simp only [hmatch] at hp
            omega))).elim
      · rename_i j j'
        cases j using Fin.cases <;> cases j' using Fin.cases
        · exact congrArg (Sigma.mk (0 : Fin (n + 1)).succ) ht
        · rename_i j'
          change k = s ⟨j', k'⟩ at ht
          subst k
          exact ((different (p j' k')).2.1.symm (Fin.ext (by
            change (w (s ⟨j', k'⟩) + 2 : Fin 3).val + 1 = (p j' k').val + 1 at hp
            simp only [hmatch] at hp
            omega))).elim
        · rename_i j
          change s ⟨j, k⟩ = k' at ht
          subst k'
          exact ((different (p j k)).2.1 (Fin.ext (by
            change (p j k).val + 1 = (w (s ⟨j, k⟩) + 2 : Fin 3).val + 1 at hp
            simp only [hmatch] at hp
            omega))).elim
        · rename_i j j'
          exact congrArg (fun a : (i : Fin n) × Fin (l i) =>
            (⟨a.1.succ.succ, a.2⟩ : (i : Fin (n + 2)) × Fin (clockLength l D i))) (hinj ht)
    · intro j
      cases j using Fin.cases
      · exact strictMono_id
      · rename_i j
        cases j using Fin.cases
        · exact strictMono_id
        · exact hm _

/-! ### Distinguishing symbols by balanced blocks -/

private def width (B : ℕ) : ℕ := (B + 2) * 4

private theorem width_pos (B : ℕ) : 0 < width B := by
  unfold width
  omega

-- The first cell gains four units of weight, the last loses four, and a middle cell balances.
-- In the selected middle cell the negative step moves from fourth place to second.
private def blockLabel (B a k : ℕ) : Fin 3 :=
  if k % 2 = 0 then 0
  else if k / 4 = 0 then 1
  else if k / 4 = B + 1 then 2
  else if (k % 4 = 1 ↔ k / 4 = a + 1) then 2 else 1

private def height (B a k : ℕ) : ℤ :=
  (if 0 < k / 4 ∧ k / 4 < B + 2 then 4 else 0) + (k % 4 : ℕ) -
    (if 2 ≤ k % 4 ∧ (k / 4 = B + 1 ∨ k / 4 = a + 1) ∧ k / 4 ≠ 0 then 4 else 0)

private def weight (p : Fin 3) : ℤ := if p = 2 then -3 else 1

private theorem height_step (B a k : ℕ) (hk : k < width B) :
    height B a (k + 1) = height B a k + weight (blockLabel B a k) := by
  unfold width at hk
  have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  have hd : (k + 1) / 4 = k / 4 + (if k % 4 = 3 then 1 else 0) := by
    split <;> omega
  have hm : (k + 1) % 4 = (k % 4 + 1) % 4 := by omega
  have he : k % 2 = k % 4 % 2 := by omega
  rcases hr with hr | hr | hr | hr <;>
    by_cases h₀ : k / 4 = 0 <;> by_cases h₁ : k / 4 = B + 1 <;>
      by_cases h₂ : k / 4 = a + 1 <;>
        simp (disch := omega) [height, weight, blockLabel, hd, hm, he, hr, h₀, h₁, h₂] <;> omega

private theorem height_nonneg (B a k : ℕ) (hk : k ≤ width B) : 0 ≤ height B a k := by
  unfold width at hk
  unfold height
  split_ifs <;> omega

private theorem height_eq_zero (B a k : ℕ) (hk : k < width B) :
    height B a k = 0 ↔ k = 0 := by
  unfold width at hk
  unfold height
  split_ifs <;> omega

private theorem height_width (B a : ℕ) : height B a (width B) = 0 := by
  unfold height width
  split_ifs <;> omega

private theorem blockLabel_injective {B a b : ℕ} (ha : a < B) (_hb : b < B)
    (h : ∀ k < width B, blockLabel B a k = blockLabel B b k) : a = b := by
  by_contra hab
  have hv := h (4 * (a + 1) + 1) (by unfold width; omega)
  unfold blockLabel at hv
  have h₂ : (4 * (a + 1) + 1) % 2 ≠ 0 := by omega
  have h₄ : (4 * (a + 1) + 1) % 4 = 1 := by omega
  have hd : (4 * (a + 1) + 1) / 4 = a + 1 := by omega
  have hneq : a ≠ B := ha.ne
  simp [h₂, h₄, hd, hneq, hab] at hv

private def expand (B : ℕ) (f : ℕ → ℕ) (k : ℕ) : Fin 3 :=
  blockLabel B (f (k / width B)) (k % width B)

private theorem cut_succ {L k : ℕ} (hL : 0 < L) :
    ((k + 1) / L = k / L ∧ (k + 1) % L = k % L + 1) ∨
      ((k + 1) / L = k / L + 1 ∧ (k + 1) % L = 0 ∧ k % L + 1 = L) := by
  have hmod := Nat.mod_lt k hL
  have he := Nat.div_add_mod k L
  by_cases hs : k % L + 1 < L
  · left
    have hd : (k + 1) / L = k / L := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_comm] at he
        omega
      · rw [Nat.succ_mul, Nat.mul_comm (k / L)]
        omega
    refine ⟨hd, ?_⟩
    have hx := Nat.div_add_mod (k + 1) L
    rw [hd] at hx
    omega
  · right
    have hh : k % L + 1 = L := by omega
    have hp : k + 1 = L * (k / L + 1) := by rw [Nat.mul_add, mul_one]; omega
    rw [hp]
    simpa [hL.ne', Nat.mul_mod_right] using hh

private theorem expand_sum (B : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    (∑ t ∈ Finset.range k, weight (expand B f t)) =
      height B (f (k / width B)) (k % width B) := by
  induction k with
  | zero => simp [height]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, expand, ← height_step _ _ _ (Nat.mod_lt k (width_pos B))]
    rcases cut_succ (k := k) (width_pos B) with ⟨hd, hm⟩ | ⟨hd, hm, h⟩
    · rw [hd, hm]
    · rw [hm, h, height_width]
      simp [height]

private theorem exists_cut {m D : ℕ} {f : Fin m → Fin D} (hf : StrictMono f) (t : ℕ) :
    ∃ r ≤ m, ∀ k : Fin m, (f k).val < t ↔ k.val < r := by
  classical
  let P (k : ℕ) := k = m ∨ ∃ a : Fin m, a.val = k ∧ t ≤ (f a).val
  have hex : ∃ k, P k := ⟨m, Or.inl rfl⟩
  let r := Nat.find hex
  have hr := Nat.find_min' hex (Or.inl rfl : P m)
  refine ⟨r, hr, fun k => ⟨?_, ?_⟩⟩
  · intro hk
    by_contra hkr
    rcases Nat.find_spec hex with hm | ⟨a, ha, hat⟩
    · omega
    · have hf' := hf.monotone (a := a) (b := k)
          (by change a.val ≤ k.val; omega)
      change (f a).val ≤ (f k).val at hf'
      omega
  · intro hk
    by_contra hkt
    exact (Nat.find_min hex hk) (Or.inr ⟨k, rfl, by omega⟩)

open scoped Classical in
private theorem prefix_sum {n D : ℕ} {l : Fin n → ℕ}
    (s : ((j : Fin n) × Fin (l j)) ≃ Fin D) (p : Fin n → ℕ → ℤ) (v : ℕ → ℤ) (t : ℕ)
    (ht : t ≤ D) (r : Fin n → ℕ) (hr : ∀ j, r j ≤ l j)
    (hcut : ∀ j (k : Fin (l j)), (s ⟨j, k⟩).val < t ↔ k.val < r j)
    (hval : ∀ a, v (s a).val = p a.1 a.2.val) :
    (∑ j, ∑ k ∈ Finset.range (r j), p j k) = ∑ k ∈ Finset.range t, v k := by
  have transport := Fintype.sum_equiv s
    (fun a => if (s a).val < t then p a.1 a.2.val else 0)
    (fun k => if k.val < t then v k.val else 0)
    (fun a => by rw [hval])
  rw [Fintype.sum_sigma] at transport
  have restrict {m u : ℕ} (hu : u ≤ m) :
      (Finset.range m).filter (· < u) = Finset.range u := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have trim (m u : ℕ) (hu : u ≤ m) (g : ℕ → ℤ) :
      (∑ k : Fin m, if k.val < u then g k.val else 0) = ∑ k ∈ Finset.range u, g k := by
    rw [Fin.sum_univ_eq_sum_range (fun k => if k < u then g k else 0),
      ← Finset.sum_filter, restrict hu]
  simp only [hcut] at transport
  simpa only [trim _ _ (hr _) _, trim _ _ ht _] using transport

private def blockIndex {m L : ℕ} (c : Fin m) (k : Fin L) : Fin (m * L) :=
  finProdFinEquiv (c, k)

private theorem blockIndex_val {m L : ℕ} (c : Fin m) (k : Fin L) :
    (blockIndex c k).val = c.val * L + k.val := by
  simp [blockIndex, finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm]

private theorem blockIndex_parts {m L : ℕ} (c : Fin m) (k : Fin L) :
    (blockIndex c k).val / L = c.val ∧ (blockIndex c k).val % L = k.val := by
  have hk := k.isLt
  rw [blockIndex_val]
  constructor
  · apply Nat.div_eq_of_lt_le
    · simp [Nat.mul_comm]
    · rw [Nat.succ_mul]
      omega
  · simp [Nat.add_mod, Nat.mod_eq_of_lt hk]

private theorem blockIndex_lt {m L : ℕ} {a b : Fin m} {k k' : Fin L}
    (h : a < b ∨ a = b ∧ k < k') : blockIndex a k < blockIndex b k' := by
  change (blockIndex a k).val < (blockIndex b k').val
  rw [blockIndex_val, blockIndex_val]
  rcases h with h | ⟨rfl, h⟩
  · have hm := Nat.mul_le_mul_right L (Nat.succ_le_of_lt (Fin.lt_def.mp h))
    rw [Nat.succ_mul] at hm
    have hk := k.isLt
    omega
  · exact Nat.add_lt_add_left (Fin.lt_def.mp h) _

private theorem blockIndex_lt_iff {m L : ℕ} {a b : Fin m} {k k' : Fin L} :
    blockIndex a k < blockIndex b k' ↔ a < b ∨ a = b ∧ k < k' := by
  refine ⟨fun h => ?_, blockIndex_lt⟩
  rcases lt_trichotomy a b with ha | rfl | ha
  · exact Or.inl ha
  · right
    refine ⟨rfl, ?_⟩
    change (blockIndex a k).val < (blockIndex a k').val at h
    rw [blockIndex_val, blockIndex_val] at h
    exact Fin.lt_def.mpr (by omega)
  · exact (lt_asymm h (blockIndex_lt (Or.inl ha))).elim

private theorem blockIndex_inj {m L : ℕ} {a b : Fin m} {k k' : Fin L}
    (h : blockIndex a k = blockIndex b k') : a = b ∧ k = k' := by
  have he := finProdFinEquiv.injective h
  exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

private theorem blockIndex_surj {m L : ℕ} (i : Fin (m * L)) :
    ∃ (a : Fin m) (k : Fin L), i = blockIndex a k := by
  obtain ⟨⟨a, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  exact ⟨a, k, rfl⟩

private theorem expand_fits {n M B : ℕ} (l : Fin n → ℕ) (w : ℕ → ℕ) (p : Fin n → ℕ → ℕ)
    (hsize : ∑ j, l j = M) (hw : ∀ k < M, w k < B) (hp : ∀ j k, k < l j → p j k < B) :
    FitsWord (D := M * width B) (l := fun j => l j * width B)
      (fun t => expand B w t.val) (fun j t => expand B (p j) t.val) ↔
      FitsWord (D := M) (l := l) (fun t => w t.val) (fun j k => p j k.val) := by
  classical
  let L := width B
  have hL : 0 < L := width_pos B
  let zero : Fin L := ⟨0, hL⟩
  have expand_at (f : ℕ → ℕ) {m : ℕ} (c : Fin m) (k : Fin L) :
      expand B f (blockIndex c k).val = blockLabel B (f c.val) k.val := by
    rw [expand, (blockIndex_parts c k).1, (blockIndex_parts c k).2]
  constructor
  · rintro ⟨s, hinj, hm, hval⟩
    have hbij : Function.Bijective s := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
      simp only [Fintype.card_sigma, Fintype.card_fin, ← Finset.sum_mul, hsize]
    let e := Equiv.ofBijective s hbij
    have atBoundary (q : ℕ) (hq : q ≤ M) :
        ∃ r : Fin n → ℕ, (∀ j, r j % L = 0) ∧
          ∀ j (k : Fin (l j * L)), (s ⟨j, k⟩).val < q * L ↔ k.val < r j := by
      choose r hr hcut using fun j => exists_cut (hm j) (q * L)
      have hs := prefix_sum e (fun j k => weight (expand B (p j) k))
        (fun k => weight (expand B w k)) (q * L) (Nat.mul_le_mul_right L hq)
        r hr hcut (fun a => congrArg weight (hval a))
      simp only [expand_sum] at hs
      have hz : (q * L) % width B = 0 := by simp [L]
      rw [hz] at hs
      have h₀ : height B (w (q * L / width B)) 0 = 0 := by simp [height]
      rw [h₀] at hs
      refine ⟨r, fun j => ?_, hcut⟩
      have hh := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i (_ : i ∈ Finset.univ) =>
          height_nonneg B _ _ (Nat.mod_lt (r i) hL).le)).mp hs j (Finset.mem_univ j)
      exact (height_eq_zero B _ _ (Nat.mod_lt (r j) hL)).mp hh
    have aligned (j : Fin n) (a : Fin (l j)) (b : Fin M)
        (h : (s ⟨j, blockIndex a zero⟩).val / L = b.val) :
        ∀ k : Fin L, s ⟨j, blockIndex a k⟩ = blockIndex b k := by
      obtain ⟨r₀, h₀, c₀⟩ := atBoundary b.val b.isLt.le
      obtain ⟨r₁, h₁, c₁⟩ := atBoundary (b.val + 1) b.isLt
      have bound : ∀ k : Fin L,
          b.val * L ≤ (s ⟨j, blockIndex a k⟩).val ∧
            (s ⟨j, blockIndex a k⟩).val < (b.val + 1) * L := by
        have base := Nat.div_add_mod (s ⟨j, blockIndex a zero⟩).val L
        rw [h, Nat.mul_comm L] at base
        have hmod := Nat.mod_lt (s ⟨j, blockIndex a zero⟩).val hL
        have hlo : ¬ (s ⟨j, blockIndex a zero⟩).val < b.val * L := by omega
        have hhi : (s ⟨j, blockIndex a zero⟩).val < (b.val + 1) * L := by
          rw [Nat.succ_mul]
          omega
        have before₀ := mt (c₀ j (blockIndex a zero)).mpr hlo
        have before₁ := (c₁ j (blockIndex a zero)).mp hhi
        simp only [blockIndex_val, zero, Nat.add_zero] at before₀ before₁
        have end₁ : (a.val + 1) * L ≤ r₁ j := by
          have hdiv := Nat.div_add_mod (r₁ j) L
          rw [h₁, Nat.add_zero, Nat.mul_comm L] at hdiv
          have ha : a.val < r₁ j / L := by
            by_contra! ha
            have := Nat.mul_le_mul_right L ha
            omega
          exact (Nat.mul_le_mul_right L ha).trans_eq hdiv
        intro k
        have klt := k.isLt
        exact ⟨by
          by_contra! ht
          have := (c₀ j (blockIndex a k)).mp ht
          rw [blockIndex_val] at this
          omega, (c₁ j (blockIndex a k)).mpr (by
            rw [blockIndex_val]
            rw [Nat.succ_mul] at end₁
            omega)⟩
      let localTime (k : Fin L) : Fin L :=
        ⟨(s ⟨j, blockIndex a k⟩).val - b.val * L, by
          have hb := bound k
          rw [Nat.succ_mul] at hb
          omega⟩
      have hlocal : StrictMono localTime := by
        intro k k' hkk
        have hs := hm j (blockIndex_lt (Or.inr ⟨rfl, hkk⟩) (a := a))
        have hk := (bound k).1
        have hk' := (bound k').1
        change (s ⟨j, blockIndex a k⟩).val < (s ⟨j, blockIndex a k'⟩).val at hs
        change (s ⟨j, blockIndex a k⟩).val - b.val * L <
          (s ⟨j, blockIndex a k'⟩).val - b.val * L
        omega
      intro k
      have he := congrArg Fin.val (show localTime k = k from hlocal.apply_eq)
      change (s ⟨j, blockIndex a k⟩).val - b.val * L = k.val at he
      apply Fin.ext
      rw [blockIndex_val]
      have := (bound k).1
      omega
    let small (a : (j : Fin n) × Fin (l j)) : Fin M :=
      ⟨(s ⟨a.1, blockIndex a.2 zero⟩).val / L,
        (Nat.div_lt_iff_lt_mul hL).mpr (s ⟨a.1, blockIndex a.2 zero⟩).isLt⟩
    have exactTime (a : (j : Fin n) × Fin (l j)) (k : Fin L) :
        s ⟨a.1, blockIndex a.2 k⟩ = blockIndex (small a) k :=
      aligned a.1 a.2 (small a) rfl k
    refine ⟨small, ?_, ?_, ?_⟩
    · rintro ⟨j, a⟩ ⟨j', a'⟩ h
      have he := hinj ((exactTime ⟨j, a⟩ zero).trans
        ((congrArg (fun b => blockIndex b zero) h).trans (exactTime ⟨j', a'⟩ zero).symm))
      have hj := congrArg Sigma.fst he
      change j = j' at hj
      subst j'
      have hi : blockIndex a zero = blockIndex a' zero := by simpa using he
      exact congrArg (Sigma.mk j) (blockIndex_inj hi).1
    · intro j a b hab
      have hs := hm j (blockIndex_lt (k := zero) (k' := zero) (Or.inl hab))
      change s ⟨j, blockIndex a zero⟩ < s ⟨j, blockIndex b zero⟩ at hs
      simp only [exactTime ⟨j, a⟩ zero, exactTime ⟨j, b⟩ zero] at hs
      simpa only [blockIndex_lt_iff, lt_irrefl, and_false, or_false] using hs
    · intro a
      apply blockLabel_injective (hw _ (small a).isLt) (hp _ _ a.2.isLt)
      intro k hk
      have hs := hval ⟨a.1, blockIndex a.2 (⟨k, hk⟩ : Fin L)⟩
      dsimp only at hs
      simp only [exactTime a, expand_at] at hs
      exact hs
  · rintro ⟨s, hinj, hm, hval⟩
    let big (a : (j : Fin n) × Fin (l j * L)) : Fin (M * L) :=
      let q := finProdFinEquiv.symm a.2
      blockIndex (s ⟨a.1, q.1⟩) q.2
    have exactTime (j : Fin n) (a : Fin (l j)) (k : Fin L) :
        big ⟨j, blockIndex a k⟩ = blockIndex (s ⟨j, a⟩) k := by
      simp only [big, blockIndex, Equiv.symm_apply_apply]
    refine ⟨big, ?_, ?_, ?_⟩
    · rintro ⟨j, a⟩ ⟨j', a'⟩ h
      obtain ⟨a, k, rfl⟩ := blockIndex_surj (L := L) a
      obtain ⟨a', k', rfl⟩ := blockIndex_surj (L := L) a'
      rw [exactTime, exactTime] at h
      have ⟨hs, hk⟩ := blockIndex_inj h
      subst k'
      exact congrArg (fun x : (j : Fin n) × Fin (l j) =>
        (⟨x.1, blockIndex x.2 k⟩ : (j : Fin n) × Fin (l j * L))) (hinj hs)
    · intro j a b hab
      obtain ⟨a, k, rfl⟩ := blockIndex_surj (L := L) a
      obtain ⟨b, k', rfl⟩ := blockIndex_surj (L := L) b
      change big ⟨j, blockIndex a k⟩ < big ⟨j, blockIndex b k'⟩
      rw [exactTime, exactTime, blockIndex_lt_iff]
      rcases blockIndex_lt_iff.mp hab with hfirst | ⟨rfl, hsecond⟩
      · exact Or.inl (hm j hfirst)
      · exact Or.inr ⟨rfl, hsecond⟩
    · rintro ⟨j, a⟩
      obtain ⟨a, k, rfl⟩ := blockIndex_surj (L := L) a
      rw [exactTime]
      change expand B w (blockIndex (s ⟨j, a⟩) k).val =
        expand B (p j) (blockIndex a k).val
      rw [expand_at, expand_at]
      exact congrArg (fun b => blockLabel B b k.val) (hval ⟨j, a⟩)

/-! ### Three rounds of vertex and edge symbols -/

private def rows {J : ℕ} {A : ℕ} (owner : Fin A → Fin 3 → Fin J) (j : Fin J) :
    List (Fin A) :=
  (List.finRange A).filter fun a => decide (∃ c, owner a c = j)

private theorem row_mem {J A : ℕ} (owner : Fin A → Fin 3 → Fin J)
    (j : Fin J) (a : Fin A) : a ∈ rows owner j ↔ ∃ c, owner a c = j := by
  simp [rows]

private theorem row_strict {J A : ℕ} (owner : Fin A → Fin 3 → Fin J) (j : Fin J) :
    StrictMono (rows owner j).get := by
  have hs := (List.pairwise_lt_finRange A).filter
    (fun a => decide (∃ c, owner a c = j))
  intro k k' h
  exact List.pairwise_iff_getElem.mp hs _ _ k.isLt k'.isLt h

private noncomputable def occurrence {J A : ℕ} (owner : Fin A → Fin 3 → Fin J)
    (a : Fin A) (c : Fin 3) : (j : Fin J) × Fin (rows owner j).length :=
  ⟨owner a c, (List.mem_iff_get.mp ((row_mem _ _ _).mpr ⟨c, rfl⟩)).choose⟩

private theorem occurrence_symbol {J A : ℕ} (owner : Fin A → Fin 3 → Fin J)
    (a : Fin A) (c : Fin 3) :
    (rows owner (occurrence owner a c).1).get (occurrence owner a c).2 = a :=
  (List.mem_iff_get.mp ((row_mem _ _ _).mpr ⟨c, rfl⟩)).choose_spec

private theorem occurrence_surj {J A : ℕ} (owner : Fin A → Fin 3 → Fin J)
    (t : (j : Fin J) × Fin (rows owner j).length) :
    ∃ (a : Fin A) (c : Fin 3), occurrence owner a c = t := by
  obtain ⟨j, k⟩ := t
  let a := (rows owner j).get k
  obtain ⟨c, hc⟩ := (row_mem owner j a).mp ((rows owner j).get_mem k)
  refine ⟨a, c, ?_⟩
  have hsym := occurrence_symbol owner a c
  generalize hd : occurrence owner a c = t at hsym ⊢
  obtain ⟨i, l⟩ := t
  have hi : i = j := (congrArg Sigma.fst hd).symm.trans hc
  subst i
  exact congrArg (Sigma.mk j) ((row_strict owner j).injective hsym)

private theorem occurrence_inj {J A : ℕ} {owner : Fin A → Fin 3 → Fin J}
    (hinj : ∀ a, Function.Injective (owner a)) :
    Function.Injective fun p : Fin A × Fin 3 => occurrence owner p.1 p.2 := by
  rintro ⟨a, c⟩ ⟨b, d⟩ h
  have hcol := congrArg (fun t => (rows owner t.1).get t.2) h
  simp only [occurrence_symbol] at hcol
  subst b
  exact Prod.ext rfl (hinj a (congrArg Sigma.fst h))

private theorem rows_length {J A : ℕ} {owner : Fin A → Fin 3 → Fin J}
    (hinj : ∀ a, Function.Injective (owner a)) :
    (∑ j, (rows owner j).length) = 3 * A := by
  let e : Fin A × Fin 3 ≃ ((j : Fin J) × Fin (rows owner j).length) :=
    Equiv.ofBijective _ ⟨occurrence_inj hinj, fun t => by
      obtain ⟨a, c, h⟩ := occurrence_surj owner t
      exact ⟨(a, c), h⟩⟩
  have he := Fintype.card_congr e
  simpa [Fintype.card_sigma, Nat.mul_comm] using he.symm

private def firstColumn {n m : ℕ} (v : Fin n) : Fin (n + (m + n)) :=
  v.castAdd (m + n)

private def edgeColumn {n m : ℕ} (e : Fin m) : Fin (n + (m + n)) :=
  (e.castAdd n).natAdd n

private def lastColumn {n m : ℕ} (v : Fin n) : Fin (n + (m + n)) :=
  (v.natAdd m).natAdd n

private def vertexJob {n m : ℕ} (v : Fin n) (c : Fin 3) : Fin (n * 3 + m) :=
  (blockIndex v c).castAdd m

private def edgeJob {n m : ℕ} (e : Fin m) : Fin (n * 3 + m) :=
  e.natAdd (n * 3)

private def edgeOwner {n m : ℕ} (es : Fin m → Fin n × Fin n) (e : Fin m)
    (c : Fin 3) : Fin (n * 3 + m) :=
  if c = 0 then vertexJob (es e).1 0
  else if c = 1 then vertexJob (es e).2 0 else edgeJob e

private def owners {n m : ℕ} (es : Fin m → Fin n × Fin n) :
    Fin (n + (m + n)) → Fin 3 → Fin (n * 3 + m) :=
  Fin.addCases vertexJob (Fin.addCases (edgeOwner es) vertexJob)

private theorem vertexJob_eq {n m : ℕ} {v v' : Fin n} {c c' : Fin 3} :
    vertexJob (m := m) v c = vertexJob v' c' ↔ v = v' ∧ c = c' := by
  constructor
  · intro h
    have he := congrArg Fin.val h
    exact blockIndex_inj (Fin.ext he)
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem vertexJob_ne_edgeJob {n m : ℕ} (v : Fin n) (c : Fin 3) (e : Fin m) :
    vertexJob v c ≠ edgeJob e := by
  intro h
  have h' := congrArg Fin.val h
  have hb := (blockIndex v c).isLt
  change (blockIndex v c).val = n * 3 + e.val at h'
  omega

private theorem owners_inj {n m : ℕ} {es : Fin m → Fin n × Fin n}
    (hloop : ∀ e, (es e).1 ≠ (es e).2) (a : Fin (n + (m + n))) :
    Function.Injective (owners es a) := by
  induction a using Fin.addCases with
  | left v =>
    intro b c h
    exact (vertexJob_eq.mp (by simpa [owners] using h)).2
  | right a =>
    induction a using Fin.addCases with
    | left e =>
      intro b c h
      simp only [owners, Fin.addCases_right, Fin.addCases_left] at h
      fin_cases b <;> fin_cases c <;>
        first
        | solve | simp_all [edgeOwner, vertexJob_eq, eq_comm]
        | exact (vertexJob_ne_edgeJob _ _ _ h).elim
        | exact (vertexJob_ne_edgeJob _ _ _ h.symm).elim
    | right v =>
      intro b c h
      exact (vertexJob_eq.mp (by simpa [owners] using h)).2

private theorem same_of_pointwise_le {a b : Fin 3 → Fin 3}
    (ha : Function.Injective a) (hb : Function.Injective b) (h : ∀ i, a i ≤ b i) :
    a = b := by
  have hj (f : Fin 3 → Fin 3) (hf : Function.Injective f) :
      (∑ j, (f j).val) = ∑ j : Fin 3, j.val := by
    let e := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf, rfl⟩)
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hs := (hj a ha).trans (hj b hb).symm
  have hz : (∑ i, ((b i).val - (a i).val)) = 0 := by
    rw [Finset.sum_tsub_distrib _ (fun i _ => Fin.le_def.mp (h i)), hs, Nat.sub_self]
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ Finset.univ) => Nat.zero_le ((b j).val - (a j).val))).mp hz i
      (Finset.mem_univ i)
  exact Fin.ext (by have := Fin.le_def.mp (h i); omega)

private def positionColor {A : ℕ} (t : Fin (3 * A)) : Fin 3 :=
  (finProdFinEquiv.symm t : Fin 3 × Fin A).1

private theorem position_eq {A : ℕ} (t : Fin (3 * A)) :
    t = blockIndex (positionColor t) (⟨t.val % A, by
      have hA : 0 < A := by have := t.isLt; omega
      exact Nat.mod_lt _ hA⟩ : Fin A) := by
  obtain ⟨c, a, rfl⟩ := blockIndex_surj t
  have hp : positionColor (blockIndex c a) = c := by simp [positionColor, blockIndex]
  simp only [hp, (blockIndex_parts c a).2]

private theorem round_mono {A : ℕ} {t t' : Fin (3 * A)} (h : t < t') :
    positionColor t ≤ positionColor t' := by
  obtain ⟨c, a, rfl⟩ := blockIndex_surj t
  obtain ⟨d, b, rfl⟩ := blockIndex_surj t'
  have h' := blockIndex_lt_iff.mp h
  simp only [positionColor, blockIndex, Equiv.symm_apply_apply]
  rcases h' with h' | ⟨rfl, -⟩
  · exact h'.le
  · exact le_rfl

private theorem spare_inj (x y : Fin 3) (hxy : x ≠ y) :
    Function.Injective (fun d : Fin 3 => if d = 0 then x else if d = 1 then y else 3 - x - y) := by
  revert x y
  decide

private theorem fits_colors {n m : ℕ} (es : Fin m → Fin n × Fin n)
    (hloop : ∀ e, (es e).1 ≠ (es e).2) :
    FitsWord (D := 3 * (n + (m + n))) (l := fun j => (rows (owners es) j).length)
      (fun t => t.val % (n + (m + n))) (fun j k => ((rows (owners es) j).get k).val) ↔
      ∃ c : Fin n → Fin 3, ∀ e, c (es e).1 ≠ c (es e).2 := by
  let A := n + (m + n)
  let W (j) := rows (owners es) j
  let owner := owners es
  have hinj := owners_inj hloop
  have geom (v : Fin n) (e : Fin m) :
      firstColumn (m := m) v < edgeColumn e ∧ edgeColumn e < lastColumn v := by
    change v.val < n + e.val ∧ n + e.val < n + (m + v.val)
    have := v.isLt
    have := e.isLt
    omega
  constructor
  · rintro ⟨s, hs, hm, hval⟩
    let paint (a : Fin A) (c : Fin 3) := positionColor (s (occurrence owner a c))
    have place (a : Fin A) (c : Fin 3) :
        s (occurrence owner a c) = blockIndex (paint a c) a := by
      have hp := hval (occurrence owner a c)
      dsimp only at hp
      rw [occurrence_symbol owner] at hp
      exact (position_eq _).trans (congrArg (blockIndex (paint a c)) (Fin.ext hp))
    have paint_inj (a : Fin A) : Function.Injective (paint a) := by
      intro c d h
      have ht := (place a c).trans ((congrArg (fun x => blockIndex x a) h).trans (place a d).symm)
      exact hinj a (congrArg Sigma.fst (hs ht))
    have ordered {a b : Fin A} {c d : Fin 3} (hab : a < b) (h : owner a c = owner b d) :
        paint a c ≤ paint b d := by
      unfold paint
      apply round_mono
      have ha := occurrence_symbol owner a c
      have hb := occurrence_symbol owner b d
      change (occurrence owner a c).1 = (occurrence owner b d).1 at h
      generalize occurrence owner a c = x at ha h ⊢
      generalize occurrence owner b d = y at hb h ⊢
      obtain ⟨j, p⟩ := x
      obtain ⟨j', q⟩ := y
      change j = j' at h
      subst j'
      apply hm j
      apply (row_strict owner j).lt_iff_lt.mp
      exact ha.trans_lt (hab.trans_eq hb.symm)
    have same (v : Fin n) : paint (firstColumn v) = paint (lastColumn v) := by
      apply same_of_pointwise_le (paint_inj _) (paint_inj _)
      intro c
      apply ordered
      · change v.val < n + (m + v.val)
        have := v.isLt
        omega
      · simp [owner, owners, firstColumn, lastColumn]
    refine ⟨fun v => paint (firstColumn v) 0, fun e he => ?_⟩
    have endpoint (v : Fin n) (c : Fin 3) (hc : owner (edgeColumn e) c = vertexJob v 0) :
        paint (edgeColumn e) c = paint (firstColumn v) 0 := by
      apply le_antisymm
      · rw [same v]
        apply ordered (geom v e).2
        simpa [owner, owners, lastColumn] using hc
      · apply ordered (geom v e).1
        simpa [owner, owners, firstColumn] using hc.symm
    have h0 := endpoint (es e).1 0 (by simp [owner, owners, edgeColumn, edgeOwner])
    have h1 := endpoint (es e).2 1 (by simp [owner, owners, edgeColumn, edgeOwner])
    exact (by decide : (0 : Fin 3) ≠ 1) (paint_inj _ (h0.trans (he.trans h1.symm)))
  · rintro ⟨c, hproper⟩
    let spare (e : Fin m) : Fin 3 := 3 - c (es e).1 - c (es e).2
    let color : Fin (n * 3 + m) → Fin 3 :=
      Fin.addCases (fun j => let vc := finProdFinEquiv.symm j; c vc.1 + vc.2) spare
    have vcolor (v : Fin n) (d : Fin 3) : color (vertexJob v d) = c v + d := by
      simp only [color, vertexJob, Fin.addCases_left, blockIndex, Equiv.symm_apply_apply]
    have distinct (a : Fin A) : Function.Injective fun d => color (owner a d) := by
      induction a using Fin.addCases with
      | left v =>
        intro b b' h
        simp only [owner, owners, Fin.addCases_left, vcolor] at h
        exact add_left_cancel h
      | right a =>
        induction a using Fin.addCases with
        | left e =>
          have he (d : Fin 3) :
              color (owner ((e.castAdd n).natAdd n) d) =
                if d = 0 then c (es e).1 else if d = 1 then c (es e).2 else spare e := by
            simp only [owner, owners, Fin.addCases_right, Fin.addCases_left, edgeOwner]
            split_ifs <;> first | rw [vcolor, Fin.add_zero] | simp [edgeJob, color]
          exact fun b b' h => spare_inj _ _ (hproper e) ((he b).symm.trans (h.trans (he b')))
        | right v =>
          intro b b' h
          simp only [owner, owners, Fin.addCases_right, vcolor] at h
          exact add_left_cancel h
    let s (a : (j : Fin (n * 3 + m)) × Fin (W j).length) :=
      blockIndex (color a.1) ((W a.1).get a.2)
    refine ⟨s, ?_, ?_, ?_⟩
    · intro x y h
      obtain ⟨a, p, rfl⟩ := occurrence_surj owner x
      obtain ⟨b, q, rfl⟩ := occurrence_surj owner y
      have he := blockIndex_inj h
      simp only [W, owner, occurrence_symbol] at he
      obtain ⟨h₁, rfl⟩ := he
      exact congrArg (occurrence owner a) (distinct a h₁)
    · intro j k k' h
      exact blockIndex_lt (Or.inr ⟨rfl, row_strict owner j h⟩)
    · intro a
      exact (blockIndex_parts _ _).2

private theorem instanceOf_wellFormed {n : ℕ} (l : Fin n → ℕ) (p : ∀ j, Fin (l j) → ℕ)
    (D : ℕ) (hD : 0 < D) (hpos : ∀ j, 0 < l j) (hp : ∀ j k, 1 ≤ p j k ∧ p j k ≤ 3)
    (ha : ∀ j (a b : Fin (l j)), b.val = a.val + 1 → p j a ≠ p j b) :
    RestrictedWellFormed (instanceOf l p D) := by
  have allJobs {P : List (ℕ × ℕ) → Prop}
      (h : ∀ j, P (List.ofFn fun k => (1, p j k))) :
      ∀ job ∈ (instanceOf l p D).2.1, P job := by
    intro job hj
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hj
    obtain ⟨j, rfl⟩ := (jobIndex (len := l) (p := p) (D := D)).surjective i
    rw [job_get]
    exact h j
  have unit : ∀ job ∈ (instanceOf l p D).2.1, ∀ t ∈ job, t.1 = 1 := by
    apply allJobs
    intro j t ht
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ht
    rfl
  refine ⟨⟨⟨by change 0 < 3; decide, allJobs ?_, allJobs ?_, allJobs ?_, hD⟩, rfl, 1, unit⟩, unit⟩
  · intro j h
    apply (hpos j).ne'
    simpa only [List.length_ofFn, List.length_nil] using congrArg List.length h
  · intro j t ht
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ht
    exact hp j k
  · intro j
    apply List.isChain_iff_getElem.mpr
    intro k hk
    simpa only [List.getElem_ofFn] using
      ha j ⟨k, by simpa using Nat.lt_of_succ_lt hk⟩ ⟨k + 1, by simpa using hk⟩ rfl

private theorem expand_adjacent (B : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    expand B f k ≠ expand B f (k + 1) := by
  have hd : 2 ∣ width B := ⟨2 * (B + 2), by unfold width; omega⟩
  simp only [expand, blockLabel, Nat.mod_mod_of_dvd _ hd]
  have he : k % 2 = 0 ∨ (k + 1) % 2 = 0 := by omega
  rcases he with h | h
  · rw [ite_eq_left h, ite_eq_right (by omega : (k + 1) % 2 ≠ 0)]
    split_ifs <;> decide
  · rw [ite_eq_right (by omega : k % 2 ≠ 0), ite_eq_left h]
    split_ifs <;> decide

private def graphSchedule {n m : ℕ} (es : Fin m → Fin n × Fin n) : JobShopSchedulingInstance :=
  let A := n + (m + n)
  let D := 3 * A * width A
  let words := rows (owners es)
  let len := fun j => (words j).length * width A
  let w : Fin D → Fin 3 := fun t => expand A (· % A) t.val
  let p : ∀ j, Fin (len j) → Fin 3 :=
    fun j t => expand A (fun k => ((words j)[k]?.map Fin.val).getD 0) t.val
  instanceOf (clockLength len D) (clockLabels w p) D

private theorem schedule_colors {n m : ℕ} (es : Fin m → Fin n × Fin n)
    (hloop : ∀ e, (es e).1 ≠ (es e).2) :
    JobShopSchedulingFeasible (graphSchedule es) ↔
      ∃ c : Fin n → Fin 3, ∀ e, c (es e).1 ≠ c (es e).2 := by
  unfold graphSchedule
  rw [timetable_iff, timetable_clocks, expand_fits _ _ _ (rows_length (owners_inj hloop))]
  · convert fits_colors es hloop using 2
    funext j k
    simp
  · intro k hk
    exact Nat.mod_lt _ (by omega)
  · intro j k hk
    simp only [List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
    exact Fin.isLt _

private theorem schedule_wellFormed {n m : ℕ} (es : Fin m → Fin n × Fin n) (hn : 0 < n) :
    RestrictedWellFormed (graphSchedule es) := by
  unfold graphSchedule
  have hD : 0 < 3 * (n + (m + n)) * width (n + (m + n)) :=
    Nat.mul_pos (by omega) (width_pos _)
  apply instanceOf_wellFormed _ _ _ hD
  · intro j
    cases j using Fin.cases
    · exact hD
    · rename_i j
      cases j using Fin.cases
      · exact hD
      · rename_i j
        have hrow : (rows (owners es) j).length > 0 := by
          induction j using Fin.addCases with
          | left i =>
            obtain ⟨v, c, rfl⟩ := blockIndex_surj i
            have hm := (row_mem (owners es) (vertexJob (m := m) v c) (firstColumn v)).mpr
              ⟨c, by simp [owners, firstColumn]⟩
            obtain ⟨k, -⟩ := List.mem_iff_get.mp hm
            exact Nat.zero_lt_of_lt k.isLt
          | right e =>
            have hm := (row_mem (owners es) (edgeJob (n := n) e) (edgeColumn e)).mpr
              ⟨2, by simp [owners, edgeColumn, edgeOwner]⟩
            obtain ⟨k, -⟩ := List.mem_iff_get.mp hm
            exact Nat.zero_lt_of_lt k.isLt
        exact Nat.mul_pos hrow (width_pos _)
  · intro j k
    have label (a : Fin 3) : 1 ≤ a.val + 1 ∧ a.val + 1 ≤ 3 :=
      ⟨Nat.succ_le_succ (Nat.zero_le _), a.isLt⟩
    cases j using Fin.cases
    · exact label _
    · rename_i j
      cases j using Fin.cases
      · exact label _
      · exact label _
  · intro j
    cases j using Fin.cases
    · intro a b h hab
      have he : (expand _ _ a.val + 1 : Fin 3) = expand _ _ b.val + 1 :=
        Fin.ext (Nat.add_right_cancel hab)
      have hh := add_right_cancel he
      rw [h] at hh
      exact expand_adjacent _ _ _ hh
    · rename_i j
      cases j using Fin.cases
      · intro a b h hab
        have he : (expand _ _ a.val + 2 : Fin 3) = expand _ _ b.val + 2 :=
          Fin.ext (Nat.add_right_cancel hab)
        have hh := add_right_cancel he
        rw [h] at hh
        exact expand_adjacent _ _ _ hh
      · intro a b h hab
        have he : expand _ _ a.val = expand _ _ b.val := Fin.ext (Nat.add_right_cancel hab)
        rw [h] at he
        exact expand_adjacent _ _ _ he

/-! ### Emitting the encoded schedule in polynomial time -/

open BitstringEncoding ComplexityTheory Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polySize polyDecode polyEncode polyLengthLe)

private theorem polyEmitRange {g : Bits → ℕ → Bits}
    (hg : ∀ {ctx fuel : Bits → Bits}, IsPolyTime ctx → IsPolyTime fuel →
      IsPolyTime fun x => g (ctx x) (fuel x).length)
    {x n : Bits → Bits} (hx : IsPolyTime x) (hn : IsPolyTime n) :
    IsPolyTime fun s => (List.range (n s).length).flatMap (g (x s)) := by
  obtain ⟨q, hq⟩ := (hg polyFirstFrame polyAfterFrame).length_bound
  let Q := (Polynomial.X + 1) * q
  let reserve (x t : Bits) := List.replicate (Q.eval (delimit x ++ t).length) false
  let state (x t y : Bits) := delimit x ++ (delimit t ++ (delimit (reserve x t) ++ y))
  let ctx := firstFrame
  let todo := firstFrame ∘ afterFrame
  let acc := afterFrame ∘ afterFrame ∘ afterFrame
  let candidate (s : Bits) :=
    state (ctx s) (todo s).tail (g (ctx s) (todo s).tail.length ++ acc s)
  let step (s : Bits) :=
    if (todo s).isEmpty then s
    else if decide ((candidate s).length ≤ s.length) then candidate s else s
  have hres {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
      IsPolyTime fun s => reserve (u s) (v s) :=
    (polyPack hu hv).comp (polySize Q)
  have hstate {u v w : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v)
      (hw : IsPolyTime w) : IsPolyTime fun s => state (u s) (v s) (w s) :=
    polyPack hu (polyPack hv (polyPack (hres hu hv) hw))
  have hctx : IsPolyTime ctx := polyFirstFrame
  have htodo : IsPolyTime todo := polyAfterFrame.comp polyFirstFrame
  have hacc : IsPolyTime acc := polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)
  have ht : IsPolyTime fun s => (todo s).tail := htodo.comp polyTail
  have hc : IsPolyTime candidate := hstate hctx ht (polyAppend (hg hctx ht) hacc)
  have hid : IsPolyTime (id : Bits → Bits) := polyDecode polyEncode
  have hstep : IsPolyTime step := polyIte (htodo.comp polyIsEmpty) hid
    (polyIte ((polyPair hid hc).comp polyLengthLe) hc hid)
  have hiter := hstep.iterate 0 (fun s => by
    simp only [length_bitEncode_bits, Nat.add_zero, step, decide_eq_true_eq]
    split_ifs <;> omega)
  have grow (x t : Bits) (b : Bool) :
      (g x t.length).length + (reserve x t).length ≤ (reserve x (b :: t)).length := by
    have hlen := hq (delimit x ++ t)
    rw [firstFrame_delimit, afterFrame_delimit] at hlen
    have he : (delimit x ++ b :: t).length = (delimit x ++ t).length + 1 := by
      simp [Nat.add_assoc]
    have hmon := TM2Composition.eval_mono q (Nat.le_succ (delimit x ++ t).length)
    simp only [reserve, List.length_replicate, Q, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, he]
    rw [Nat.add_mul (_ + 1) 1, Nat.one_mul]
    exact (Nat.add_le_add hlen (Nat.mul_le_mul_left _ hmon)).trans
      ((Nat.add_comm _ _).le.trans (Nat.add_le_add_left hmon _))
  have run (x t y : Bits) (k : ℕ) (hk : t.length ≤ k) :
      acc (step^[k] (state x t y)) = (List.range t.length).flatMap (g x) ++ y := by
    induction t generalizing k y with
    | nil =>
      have hi : step^[k] (state x [] y) = state x [] y := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih (Nat.zero_le k)]
          simp [step, state, todo]
      simp [hi, acc, state]
    | cons b t ih =>
      cases k with
      | zero => simp at hk
      | succ k =>
        have hEq : candidate (state x (b :: t) y) = state x t (g x t.length ++ y) := by
          simp [candidate, state, ctx, todo, acc]
        have hle : (candidate (state x (b :: t) y)).length ≤ (state x (b :: t) y).length := by
          rw [hEq]
          have hgrow := grow x t b
          simp only [state, List.length_append, length_delimit, List.length_cons]
          omega
        have hstepEq : step (state x (b :: t) y) = state x t (g x t.length ++ y) := by
          simp only [step, todo, Function.comp_apply, state, afterFrame_delimit,
            firstFrame_delimit, List.isEmpty_cons, Bool.false_eq_true, ite_false, decide_eq_true_eq]
          rw [ite_eq_left (by simpa only [state] using hle)]
          exact hEq
        rw [Function.iterate_succ_apply, hstepEq, ih _ _ (by simpa using hk)]
        simp [List.range_succ, List.append_assoc]
  have hcomp := ((hstate hx hn (polyConst [])).comp hiter).comp hacc
  convert hcomp using 2 with s
  have hle : (n s).length ≤ (bitEncode (state (x s) (n s) [])).length + 1 := by
    simp only [state, length_bitEncode_bits, List.length_append, length_delimit]
    omega
  simpa [Function.comp_def] using (run (x s) (n s) [] _ hle).symm

open Cslib.Complexity.Refuters (unary)

-- Delimit a unary vertex count, then delimit each pair of unary endpoints.
private def graphStep : Fin 3 → Bool → Fin 3 × Bits
  | 0, true => (0, [true, true])
  | 0, false => (1, [false])
  | 1, true => (1, [true, true, true, true])
  | 1, false => (2, [true, false])
  | _, true => (2, [true, true])
  | _, false => (1, [false])

private def graphFrames : Bits → Bits := scan graphStep (fun _ => []) 0

private def edgePayload (e : ℕ × ℕ) : Bits := delimit (unary e.1) ++ unary e.2

private theorem graphFrames_encode (n : ℕ) (es : List (ℕ × ℕ)) :
    graphFrames (encodeE n es) = delimit (unary n) ++ (es.map (delimit ∘ edgePayload)).flatten := by
  have finish (v : ℕ) (r : Bits) :
      scan graphStep (fun _ => []) 2 (unary v ++ false :: r) =
        delimit (unary v) ++ scan graphStep (fun _ => []) 1 r := by
    induction v with
    | zero => rfl
    | succ v ih =>
      simpa [unary, List.replicate_succ, scan, graphStep, delimit, Nat.mul_succ,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        congrArg (fun x => true :: true :: x) ih
  have lower (u v : ℕ) (r : Bits) :
      scan graphStep (fun _ => []) 1 (unary u ++ false :: (unary v ++ false :: r)) =
        delimit (edgePayload (u, v)) ++ scan graphStep (fun _ => []) 1 r := by
    induction u with
    | zero =>
      have h := finish v r
      simpa [unary, scan, graphStep, edgePayload, delimit] using
        congrArg (fun x => true :: false :: x) h
    | succ u ih =>
      simpa [unary, List.replicate_succ, scan, graphStep, edgePayload, delimit] using
        congrArg (fun x => true :: true :: true :: true :: x) ih
  have scanEdges : scan graphStep (fun _ => []) 1 (edgeBits es) =
      (es.map (delimit ∘ edgePayload)).flatten := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rcases e with ⟨u, v⟩
      rw [List.map_cons, List.flatten_cons]
      have hbits : edgeBits ((u, v) :: es) =
          unary u ++ false :: (unary v ++ false :: edgeBits es) := by
        simp [edgeBits, unary, List.append_assoc]
      rw [hbits, lower, ih]
      rfl
  unfold graphFrames
  change scan graphStep (fun _ => []) 0 (unary n ++ false :: edgeBits es) = _
  rw [← scanEdges]
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa [unary, List.replicate_succ, scan, graphStep, delimit] using
      congrArg (fun x => true :: true :: x) ih

private def vCount : Bits → Bits := firstFrame
private def eCount : Bits → Bits := FrameMap.frameMarks ∘ afterFrame
private def alphabet (z : Bits) : Bits := vCount z ++ (eCount z ++ vCount z)

private theorem polyECount : IsPolyTime eCount :=
  polyAfterFrame.comp (polyScan _ _ _)

private theorem polyAlphabet : IsPolyTime alphabet :=
  polyAppend polyFirstFrame (polyAppend polyECount polyFirstFrame)

open Cslib.Complexity.PolynomialEncoding.UnaryNat (component run_raw) in
private theorem polyNumeral (p : Polynomial ℕ) :
    IsPolyTime fun x : Bits => bitEncode (p.eval x.length) := by
  have h :
      IsPolyTime fun x : Bits => Computability.encodeNat x.length := by
    apply Cslib.Complexity.Host.isPolyTime_reduction
      (c := component false) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
      (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done)
      (Equiv.refl Bool) _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
    intro x
    obtain ⟨v, s, hrun, hout, _⟩ := run_raw x.length [] false
      (Function.update (fun _ => []) .A (x.map fun _ => EmitSS.U))
      (by simp [TM2Program.cnt]) (by simp) (by simp) (by simp) (by simp)
    exact ⟨v, s, by simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] using hrun, by simpa using hout⟩
  simpa [BinaryNatEncoding.bitEncode_nat, Function.comp_def] using (polySize p).comp h

private theorem polyEqualLength {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => decide ((u s).length = (v s).length) := by
  have h₁ := (polyPair hu hv).comp polyLengthLe
  have h₂ := (polyPair hv hu).comp polyLengthLe
  convert IsPolyTime.combine Bool.and h₁ h₂ using 2 with s
  change decide ((u s).length = (v s).length) =
    (decide ((v s).length ≤ (u s).length) && decide ((u s).length ≤ (v s).length))
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  omega

private def taskBits (r p : Fin 3) : Bits :=
  delimit (bitEncode ((1, (p + r).val + 1) : ℕ × ℕ))

private def cellBits (r p q : Fin 3) : Bits :=
  taskBits r 0 ++ taskBits r p ++ taskBits r 0 ++ taskBits r q

private def emitCell (r : Fin 3) (B a q : ℕ) : Bits :=
  if q = 0 then cellBits r 1 1
  else if q = B + 1 then cellBits r 2 2
  else if q = a + 1 then cellBits r 2 1 else cellBits r 1 2

private def emitBlock (r : Fin 3) (B a : ℕ) : Bits :=
  (List.range (B + 2)).flatMap (emitCell r B a)

private theorem polyEmitBlock (r : Fin 3) {b a : Bits → Bits} (hb : IsPolyTime b)
    (ha : IsPolyTime a) : IsPolyTime fun s => emitBlock r (b s).length (a s).length := by
  have hp := polyEmitRange
    (g := fun z q => emitCell r (firstFrame z).length (afterFrame z).length q)
    (fun {ctx fuel} hc hf => by
      simpa [emitCell, Function.comp_def] using
        polyIte (polyEqualLength hf (polyConst [])) (polyConst (cellBits r 1 1))
          (polyIte (polyEqualLength hf
            (polyAppend (hc.comp polyFirstFrame) (polyConst [false]))) (polyConst (cellBits r 2 2))
            (polyIte (polyEqualLength hf
              (polyAppend (hc.comp polyAfterFrame) (polyConst [false])))
              (polyConst (cellBits r 2 1)) (polyConst (cellBits r 1 2)))))
    (polyPack hb ha) (polyAppend hb (polyConst [false, false]))
  simpa [emitBlock] using hp

private def edgeAt (z : Bits) (e : ℕ) : Bits := frameAt (bitEncode e) (afterFrame z)

private def incident (z : Bits) (v e : ℕ) : Bool :=
  decide ((firstFrame (edgeAt z e)).length = v) ||
    decide ((afterFrame (edgeAt z e)).length = v)

private def middle (z : Bits) (v : ℕ) : Bits :=
  (List.range (eCount z).length).flatMap fun e =>
    if incident z v e then emitBlock 0 (alphabet z).length ((vCount z).length + e) else []

private theorem polyMiddle {z v : Bits → Bits} (hz : IsPolyTime z) (hv : IsPolyTime v) :
    IsPolyTime fun x => middle (z x) (v x).length := by
  have h := polyEmitRange
    (g := fun c e => if incident (firstFrame c) (afterFrame c).length e then
      emitBlock 0 (alphabet (firstFrame c)).length ((vCount (firstFrame c)).length + e) else [])
    (fun {ctx f} hctx hf => by
      have hg := hctx.comp polyFirstFrame
      have hv' := hctx.comp polyAfterFrame
      have he := polyFrameAt (hf.comp (polyNumeral Polynomial.X)) (hg.comp polyAfterFrame)
      have hi := IsPolyTime.combine Bool.or
        (polyEqualLength (he.comp polyFirstFrame) hv')
        (polyEqualLength (he.comp polyAfterFrame) hv')
      have hb := polyEmitBlock 0 (hg.comp polyAlphabet) (polyAppend (hg.comp polyFirstFrame) hf)
      convert polyIte hi hb (polyConst []) using 2 with x
      simp only [incident, edgeAt, vCount, Function.comp_apply, Polynomial.eval_X,
        List.length_append]
      rfl)
    (polyPack hz hv) (hz.comp polyECount)
  simpa [middle] using h

private def vertexBits (z : Bits) (v : ℕ) : Bits :=
  let B := (alphabet z).length
  let a := emitBlock 0 B v
  let b := emitBlock 0 B ((vCount z).length + (eCount z).length + v)
  delimit (a ++ middle z v ++ b) ++ delimit (a ++ b) ++ delimit (a ++ b)

private theorem polyVertexBits {z v : Bits → Bits} (hz : IsPolyTime z) (hv : IsPolyTime v) :
    IsPolyTime fun x => vertexBits (z x) (v x).length := by
  have ha := polyEmitBlock 0 (hz.comp polyAlphabet) hv
  have hb := polyEmitBlock 0 (hz.comp polyAlphabet)
    (polyAppend (polyAppend (hz.comp polyFirstFrame) (hz.comp polyECount)) hv)
  have hmid := polyMiddle hz hv
  have hd := (polyAppend ha hb).comp polyDelimit
  simpa [vertexBits, vCount, Nat.add_assoc] using
    polyAppend (polyAppend ((polyAppend (polyAppend ha hmid) hb).comp polyDelimit) hd) hd

private def edgeBitsJob (z : Bits) (e : ℕ) : Bits :=
  delimit (emitBlock 0 (alphabet z).length ((vCount z).length + e))

private theorem polyEdgeBitsJob {z e : Bits → Bits} (hz : IsPolyTime z) (he : IsPolyTime e) :
    IsPolyTime fun x => edgeBitsJob (z x) (e x).length := by
  simpa [edgeBitsJob, vCount, Function.comp_def] using
    (polyEmitBlock 0 (hz.comp polyAlphabet) (polyAppend (hz.comp polyFirstFrame) he)).comp
      polyDelimit

private def clockBits (r : Fin 3) (z : Bits) : Bits :=
  let B := (alphabet z).length
  let round := (List.range B).flatMap (emitBlock r B)
  delimit (round ++ round ++ round)

private theorem polyClockBits (r : Fin 3) : IsPolyTime (clockBits r) := by
  have hid : IsPolyTime (id : Bits → Bits) := polyDecode polyEncode
  have h := polyEmitRange (g := fun z a => emitBlock r (alphabet z).length a)
    (fun hz ha => polyEmitBlock r (hz.comp polyAlphabet) ha) hid polyAlphabet
  exact (polyAppend (polyAppend h h) h).comp polyDelimit

private def emitSchedule (z : Bits) : Bits :=
  let B := (alphabet z).length
  let vertexRows := (List.range (vCount z).length).flatMap (vertexBits z)
  let edgeRows := (List.range (eCount z).length).flatMap (edgeBitsJob z)
  delimit (bitEncode (3 : ℕ)) ++
    (delimit (clockBits 1 z ++ clockBits 2 z ++ vertexRows ++ edgeRows) ++
      bitEncode (3 * B * width B))

private theorem polyEmitSchedule : IsPolyTime emitSchedule := by
  have hid : IsPolyTime (id : Bits → Bits) := polyDecode polyEncode
  have hv := polyEmitRange (fun hz hv => polyVertexBits hz hv) hid
    (polyFirstFrame : IsPolyTime vCount)
  have he := polyEmitRange (fun hz he => polyEdgeBitsJob hz he) hid polyECount
  have hc := polyAppend (polyClockBits 1) (polyClockBits 2)
  have hj := polyAppend (polyAppend hc hv) he
  let p : Polynomial ℕ := Polynomial.C 3 * Polynomial.X *
    ((Polynomial.X + Polynomial.C 2) * Polynomial.C 4)
  have hd := polyAlphabet.comp (polyNumeral p)
  change IsPolyTime (fun z => emitSchedule z)
  simpa [emitSchedule, width, vCount, p] using
    polyAppend (polyConst (delimit (bitEncode (3 : ℕ)))) (polyPack hj hd)

private theorem flat_range {α : Type} {n : ℕ} (f : ℕ → List α) :
    (List.range n).flatMap f = (List.ofFn fun i : Fin n => f i.val).flatten := by
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  rfl

private theorem flat_product {α : Type} {m L : ℕ} (f : Fin (m * L) → List α) :
    (List.ofFn f).flatten =
      (List.ofFn fun a : Fin m =>
        (List.ofFn fun k : Fin L => f (blockIndex a k)).flatten).flatten := by
  rw [List.ofFn_mul, List.flatten_flatten, List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext a
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext k
  exact congrArg f (Fin.ext (blockIndex_val a k).symm)

private theorem emitCell_eq (r : Fin 3) (B a q : ℕ) :
    emitCell r B a q =
      (List.ofFn fun k : Fin 4 => taskBits r (blockLabel B a (q * 4 + k.val))).flatten := by
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
  change emitCell r B a q =
    taskBits r (blockLabel B a (q * 4)) ++ (taskBits r (blockLabel B a (q * 4 + 1)) ++
      (taskBits r (blockLabel B a (q * 4 + 2)) ++ taskBits r (blockLabel B a (q * 4 + 3))))
  have hdiv (k : ℕ) (hk : k < 4) : (q * 4 + k) / 4 = q := by omega
  have hmod (k : ℕ) (hk : k < 4) : (q * 4 + k) % 4 = k := by omega
  simp only [emitCell, cellBits, blockLabel, hdiv 1 (by decide), hdiv 3 (by decide),
    hmod 1 (by decide), hmod 3 (by decide)]
  have h₀ : q * 4 % 2 = 0 := by omega
  have h₁ : (q * 4 + 1) % 2 ≠ 0 := by omega
  have h₂ : (q * 4 + 2) % 2 = 0 := by omega
  have h₃ : (q * 4 + 3) % 2 ≠ 0 := by omega
  simp only [h₀, h₁, h₂, h₃, ↓reduceIte]
  by_cases h0 : q = 0 <;> by_cases hB : q = B + 1 <;> by_cases ha : q = a + 1 <;>
    simp (disch := omega) [h0, hB, ha, List.append_assoc]
  split_ifs <;> rfl

private theorem emitBlock_eq (r : Fin 3) (B a : ℕ) :
    emitBlock r B a =
      (List.ofFn fun k : Fin (width B) => taskBits r (blockLabel B a k.val)).flatten := by
  unfold emitBlock
  rw [flat_range, width, flat_product]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext q
  rw [emitCell_eq]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext k
  rw [blockIndex_val]

private theorem expanded_bits (r : Fin 3) (B m : ℕ) (f : ℕ → ℕ) :
    bitEncode (List.ofFn fun k : Fin (m * width B) => (1, (expand B f k.val + r).val + 1)) =
      (List.range m).flatMap fun k => emitBlock r B (f k) := by
  rw [DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_def, List.map_ofFn,
    flat_product, flat_range]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext a
  rw [emitBlock_eq]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext k
  change taskBits r (expand B f (blockIndex a k).val) = taskBits r (blockLabel B (f a.val) k.val)
  rw [expand, (blockIndex_parts a k).1, (blockIndex_parts a k).2]

private theorem job_word (r : Fin 3) (B : ℕ) (xs : List (Fin B)) :
    bitEncode (List.ofFn fun k : Fin (xs.length * width B) =>
      (1, (expand B (fun j => (xs[j]?.map Fin.val).getD 0) k.val + r).val + 1)) =
      xs.flatMap fun a => emitBlock r B a.val := by
  rw [expanded_bits, flat_range]
  conv_rhs => rw [← List.ofFn_get xs]
  rw [List.flatMap_def, List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  simp

private theorem clock_word (r : Fin 3) (B : ℕ) (z : Bits) (hB : (alphabet z).length = B) :
    delimit (bitEncode (List.ofFn fun k : Fin (3 * B * width B) =>
      (1, (expand B (· % B) k.val + r).val + 1))) = clockBits r z := by
  rw [expanded_bits]
  simp only [clockBits, hB]
  apply congrArg delimit
  rw [flat_range, flat_product]
  simp only [(blockIndex_parts _ _).2]
  rw [← flat_range]
  simp [List.ofFn_succ, List.ofFn_zero, List.append_assoc]

private theorem finRange_split (a b : ℕ) :
    List.finRange (a + b) = (List.finRange a).map (Fin.castAdd b) ++
      (List.finRange b).map (Fin.natAdd a) := by
  change List.ofFn id = List.map (Fin.castAdd b) (List.ofFn id) ++
    List.map (Fin.natAdd a) (List.ofFn id)
  rw [List.ofFn_add, List.map_ofFn, List.map_ofFn]
  rfl

private theorem finRange_single {n : ℕ} (v : Fin n) :
    (List.finRange n).filter (fun x => decide (x = v)) = [v] := by
  generalize hl : (List.finRange n).filter (fun x => decide (x = v)) = xs
  have hm : v ∈ xs := by rw [← hl]; simp
  have hu (x) (hx : x ∈ xs) : x = v := by
    rw [← hl] at hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  have hn : xs.Nodup := hl ▸ (List.nodup_finRange n).filter _
  cases xs with
  | nil => exact False.elim (List.not_mem_nil hm)
  | cons a as =>
    have hv : a = v := hu a List.mem_cons_self
    subst a
    have ht : as = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro b hb
      have h := hu b (List.mem_cons_of_mem _ hb)
      exact (List.nodup_cons.mp hn).1 (h ▸ hb)
    rw [ht]

private theorem rows_segments {n m : ℕ} (es : Fin m → Fin n × Fin n) (j : Fin (n * 3 + m)) :
    rows (owners es) j =
      ((List.finRange n).filter fun v => decide (∃ c, vertexJob (m := m) v c = j)).map
        firstColumn ++
      (((List.finRange m).filter fun e => decide (∃ c, edgeOwner es e c = j)).map edgeColumn ++
        ((List.finRange n).filter fun v => decide (∃ c, vertexJob (m := m) v c = j)).map
          lastColumn) := by
  simp only [rows, finRange_split, List.filter_append, List.filter_map, List.map_append,
    owners, List.map_map, Function.comp_def, Fin.addCases_left, Fin.addCases_right]
  rfl

private theorem rows_vertex {n m : ℕ} (es : Fin m → Fin n × Fin n) (v : Fin n) (c : Fin 3) :
    rows (owners es) (vertexJob v c) =
      firstColumn v ::
        (((List.finRange m).filter fun e =>
          decide (c = 0 ∧ ((es e).1 = v ∨ (es e).2 = v))).map edgeColumn ++ [lastColumn v]) := by
  rw [rows_segments]
  simp only [vertexJob_eq, exists_and_left, exists_eq, and_true, finRange_single, List.map_cons,
    List.map_nil, List.singleton_append]
  congr 2
  apply congrArg (List.map edgeColumn)
  congr 1
  funext e
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨d, hd⟩
    fin_cases d
    · obtain ⟨h, h'⟩ := vertexJob_eq.mp hd
      exact ⟨h'.symm, Or.inl h⟩
    · obtain ⟨h, h'⟩ := vertexJob_eq.mp hd
      exact ⟨h'.symm, Or.inr h⟩
    · exact (vertexJob_ne_edgeJob _ _ _ hd.symm).elim
  · rintro ⟨rfl, h | h⟩
    · exact ⟨0, by simp [edgeOwner, h]⟩
    · exact ⟨1, by simp [edgeOwner, h]⟩

private theorem rows_edge {n m : ℕ} (es : Fin m → Fin n × Fin n) (e : Fin m) :
    rows (owners es) (edgeJob e) = [edgeColumn e] := by
  rw [rows_segments]
  have exists_edge (u : Fin m) : (∃ d, edgeOwner es u d = edgeJob e) ↔ u = e := by
    constructor
    · rintro ⟨d, hd⟩
      fin_cases d
      · exact (vertexJob_ne_edgeJob _ _ _ hd).elim
      · exact (vertexJob_ne_edgeJob _ _ _ hd).elim
      · exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hd))
    · rintro rfl
      exact ⟨2, by simp [edgeOwner]⟩
  simp [exists_edge, vertexJob_ne_edgeJob, finRange_single]

private def typedEdges {n : ℕ} (es : List (ℕ × ℕ)) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    Fin es.length → Fin n × Fin n :=
  fun e => (⟨(es.get e).1, (hb _ (es.get_mem e)).1⟩, ⟨(es.get e).2, (hb _ (es.get_mem e)).2⟩)

private theorem filter_flatMap {α β : Type} (l : List α) (p : α → Bool) (f : α → List β) :
    (l.filter p).flatMap f = l.flatMap fun a => if p a then f a else [] := by
  induction l with
  | nil => rfl
  | cons a l ih => cases hp : p a <;> simp [hp, ih]

private theorem emitSchedule_encode {n : ℕ} (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    emitSchedule (graphFrames (encodeE n es)) = bitEncode (graphSchedule (typedEdges es hb)) := by
  let z := delimit (unary n) ++ (es.map (delimit ∘ edgePayload)).flatten
  let m := es.length
  let A := n + (m + n)
  let E := typedEdges es hb
  have hn : (vCount z).length = n := by simp [vCount, z, unary]
  have hm : (eCount z).length = m := by
    simp only [eCount, Function.comp_apply, z, afterFrame_delimit]
    rw [← List.map_map, FrameMap.frameMarks_frames]
    simp [m]
  have hA : (alphabet z).length = A := by simp [alphabet, hn, hm, A]
  have readEdge (e : Fin m) : edgeAt z e.val = edgePayload (es.get e) := by
    simp only [edgeAt, z, afterFrame_delimit, frameAt, ← List.map_map,
      undelimitBlocks_flatten_delimit, BinaryNatEncoding.bitEncode_nat,
      Computability.decode_encodeNat]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e.isLt]
  have middle_eq (v : Fin n) :
      middle z v.val = (((List.finRange m).filter fun e =>
        decide ((E e).1 = v ∨ (E e).2 = v)).map (edgeColumn (n := n))).flatMap
        (fun a => emitBlock 0 A a.val) := by
    simp only [middle, hm, hn, hA, flat_range, List.ofFn_eq_map,
      List.flatMap_map, filter_flatMap]
    apply List.flatMap_congr
    intro e _
    simp only [incident, readEdge e, edgePayload, firstFrame_delimit, afterFrame_delimit,
      unary, List.length_replicate, E, typedEdges, Fin.ext_iff, Bool.decide_or, edgeColumn,
      Fin.val_natAdd, Fin.val_castAdd]
  let row (j : Fin (n * 3 + m)) := rows (owners E) j
  let tasks (r : Fin 3) (f : ℕ → ℕ) (L : ℕ) :=
    List.ofFn fun k : Fin (L * width A) => (1, (expand A f k.val + r).val + 1)
  let job (j : Fin (n * 3 + m)) :=
    tasks 0 (fun i => ((row j)[i]?.map Fin.val).getD 0) (row j).length
  let code (j : Fin (n * 3 + m)) := delimit (bitEncode (job j))
  have code_eq (j : Fin (n * 3 + m)) :
      code j = delimit ((row j).flatMap (fun a => emitBlock 0 A a.val)) :=
    congrArg delimit (job_word 0 A (row j))
  have vertex (v : Fin n) :
      vertexBits z v.val = (List.ofFn fun c : Fin 3 => code (vertexJob v c)).flatten := by
    simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
    change vertexBits z v.val = code (vertexJob v 0) ++ (code (vertexJob v 1) ++
      code (vertexJob v 2))
    simp only [code_eq, row, rows_vertex, vertexBits, hA, hn, hm, middle_eq]
    simp [List.flatMap_cons, List.flatMap_append, firstColumn, lastColumn, List.append_assoc,
      Nat.add_assoc, m]
  have edge (e : Fin m) : edgeBitsJob z e.val = code (edgeJob e) := by
    simp [code_eq, row, rows_edge, edgeBitsJob, hA, hn, edgeColumn]
  have codes : (List.ofFn code).flatten =
      (List.range n).flatMap (vertexBits z) ++ (List.range m).flatMap (edgeBitsJob z) := by
    rw [List.ofFn_add, List.flatten_append, flat_product, flat_range, flat_range]
    exact congrArg₂ List.append (congrArg List.flatten (congrArg List.ofFn (funext vertex)).symm)
      (congrArg List.flatten (congrArg List.ofFn (funext edge)).symm)
  have hc : (graphSchedule E).2.1 =
      tasks 1 (· % A) (3 * A) :: tasks 2 (· % A) (3 * A) :: List.ofFn job := by
    dsimp only [graphSchedule, instanceOf]
    rw [List.ofFn_succ, List.ofFn_succ]
    conv_rhs => simp only [job, tasks, Fin.add_zero]
    rfl
  have hcode : bitEncode (List.ofFn job) = (List.ofFn code).flatten := by
    rw [DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_def, List.map_ofFn]
    rfl
  rw [graphFrames_encode]
  change emitSchedule z =
    delimit (bitEncode (3 : ℕ)) ++
      (delimit (bitEncode (graphSchedule E).2.1) ++ bitEncode (3 * A * width A))
  simp only [emitSchedule, hA, hn, hm, hc]
  congr 2
  rw [DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_cons, List.flatMap_cons,
    ← DenseSAT.Converter.bitEncode_eq_flatMap, hcode, codes]
  have h₁ := clock_word 1 A z hA
  have h₂ := clock_word 2 A z hA
  change delimit (bitEncode (tasks 1 (· % A) (3 * A))) = clockBits 1 z at h₁
  change delimit (bitEncode (tasks 2 (· % A) (3 * A))) = clockBits 2 z at h₂
  simp [h₁, h₂, List.append_assoc]

private theorem color_graph_range (x : Bits) :
    ∃ (n : ℕ) (es : List (ℕ × ℕ)), 0 < n ∧ reduceCol x = encodeE n es ∧
      ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
  unfold reduceCol
  split
  · rename_i φ _
    exact ⟨_, _, by have := (colGood_colSt φ).three_le; omega, rfl,
      fun e he => (colGood_colSt φ).em_lt e (List.mem_reverse.mp he)⟩
  · exact ⟨_, _, by decide, rfl, by decide⟩

/-- SAT has a polynomial-time reduction to three-processor unit-time job-shop scheduling
whose output on every bit string is the canonical encoding of a well-formed instance. -/
public theorem exists_satDec_reduction_wellFormed :
    ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x,
      (∃ i, f x = bitEncode i ∧ RestrictedWellFormed i) ∧
      Cslib.CookLevin.satDec x = threeProcessorUnitJobShopDec (f x) := by
  let reduce := emitSchedule ∘ graphFrames ∘ reduceCol
  have hframes : IsPolyTime graphFrames := polyScan _ _ _
  refine ⟨reduce, (isPolyTime_reduceCol.comp hframes).comp polyEmitSchedule, fun x => ?_⟩
  obtain ⟨n, es, hn, hx, hb⟩ := color_graph_range x
  let hr (e) (he : e ∈ es) : e.1 < n ∧ e.2 < n := ⟨(hb e he).1, (hb e he).2.1⟩
  have hbounds : ∀ e ∈ es, e.1 < n ∧ e.2 < n := hr
  let E := typedEdges es hr
  have hout : reduce x = bitEncode (graphSchedule E) := by
    change emitSchedule (graphFrames (reduceCol x)) = _
    rw [hx, emitSchedule_encode es hr]
  refine ⟨⟨_, hout, schedule_wellFormed E hn⟩, ?_⟩
  have hloop (e : Fin es.length) : (E e).1 ≠ (E e).2 :=
    fun h => (hb _ (es.get_mem e)).2.2 (congrArg Fin.val h)
  rw [satDec_eq_col3Dec_reduceCol, hout, hx]
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hb]
  simp only [threeProcessorUnitJobShopDec, bitDecode_bitEncode, decide_eq_true_eq,
    schedule_wellFormed E hn, true_and, schedule_colors E hloop]
  constructor
  · rintro ⟨_, c, hc⟩
    exact ⟨fun v => c v.val, fun e => hc _ (es.get_mem e)⟩
  · rintro ⟨c, hc⟩
    refine ⟨hbounds, fun v => if hv : v < n then c ⟨v, hv⟩ else 0, fun e he => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
    simp only [dite_eq_left (hr _ (es.get_mem i)).1, dite_eq_left (hr _ (es.get_mem i)).2]
    exact hc i

/-- **SAT reduces to JOB-SHOP SCHEDULING with `m = 3` processors when every task has length `1`
(`J3|p_ij=1|C_max`).** The reduction is polynomial-time and preserves the decision on every bit
string.

For the underlying NP-hardness result: Lenstra and Rinnooy Kan (1979); Garey and Johnson (1979),
[SS18], comment; Brucker and Knust's classification. -/
public theorem satDec_polyManyOneRed_threeProcessorUnitJobShop :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeProcessorUnitJobShopDec := by
  obtain ⟨f, hf, h⟩ := exists_satDec_reduction_wellFormed
  exact ⟨f, hf, fun x => (h x).2⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitJobShop
