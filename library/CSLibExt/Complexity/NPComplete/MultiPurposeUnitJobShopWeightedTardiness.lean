/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardinessDefs
public import CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardinessMemNP

import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# SAT reduces to two-machine unit-time job-shop weighted tardiness

`satDec_polyManyOneRed_multiPurposeUnitJobShopWeightedTardiness` composes the reduction from
SAT to graph 3-colorability with the exact four-bin packing construction. In the job shop,
a clock job alternates the two machines in blocks of equal length. Each item uses the second
machine for its size in unit operations, then the first machine for the same number of
operations. A common due date and a zero tardiness bound force both machines to be full,
and each item must run within a single pair of blocks.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardiness

open MultiPurposeJobShopThreeJobs
  (Operation opLength eligible IsMPMJobShopSchedule MPMWellFormed)
open Finset

private def slotMachine (B k : ℕ) : ℕ := if (k / B) % 2 = 0 then 1 else 2

private def itemMachine (w k : ℕ) : ℕ := if k < w then 2 else 1

private abbrev Jobs := List (List (ℕ × List ℕ))

private def packingJobs (p B : ℕ) (ws : List ℕ) : Jobs :=
  List.ofFn (fun k : Fin (2 * (p * B)) => (1, [slotMachine B k])) ::
    ws.map fun w => List.ofFn (fun k : Fin (2 * w) => (1, [itemMachine w k]))

private def packingInstance (p B : ℕ) (ws : List ℕ) :
    MultiPurposeUnitJobShopWeightedTardinessInstance :=
  let jobs := packingJobs p B ws
  ((2, jobs, 0), List.replicate jobs.length (2 * (p * B), 1))

private lemma packing_wellFormed (p B : ℕ) (ws : List ℕ)
    (horizon : 0 < p * B) (pos : ∀ w ∈ ws, 0 < w) :
    WellFormed (packingInstance p B ws) := by
  have op (j) (hj : j ∈ packingJobs p B ws) (o) (ho : o ∈ j) :
      o.1 = 1 ∧ o.2 ≠ [] ∧ (∀ m ∈ o.2, 1 ≤ m ∧ m ≤ 2) := by
    rcases List.mem_cons.mp hj with rfl | hj
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ho
      simp only [List.mem_singleton, forall_eq, true_and, slotMachine]
      split <;> decide
    · obtain ⟨w, _, rfl⟩ := List.mem_map.mp hj
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ho
      simp only [List.mem_singleton, forall_eq, true_and, itemMachine]
      split <;> decide
  refine ⟨⟨rfl, ?_, fun j hj o ho => (op j hj o ho).2.1,
    fun j hj o ho => (op j hj o ho).2.2⟩, fun j hj o ho => (op j hj o ho).1, by simp
      [packingInstance]⟩
  intro j hj
  change j ∈ packingJobs p B ws at hj
  rcases List.mem_cons.mp hj with rfl | hj
  · exact List.ne_nil_of_length_pos (by rw [List.length_ofFn]; omega)
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hj
    exact List.ne_nil_of_length_pos (by rw [List.length_ofFn]; have := pos w hw; omega)

-- The clock is job zero. The tail consists of the item chains.
private def jobLength {n : ℕ} (H : ℕ) (w : Fin n → ℕ) : Fin (n + 1) → ℕ :=
  Fin.cons H (fun j => 2 * w j)

private def machine {n : ℕ} (B : ℕ) (w : Fin n → ℕ) (j : Fin (n + 1)) (k : ℕ) : ℕ :=
  Fin.cons (α := fun _ => ℕ) (slotMachine B k) (fun j => itemMachine (w j) k) j

private lemma length_packingJobs (p B : ℕ) (ws : List ℕ) :
    (packingJobs p B ws).length = ws.length + 1 := by
  simp [packingJobs]

private lemma row_length (p B : ℕ) (ws : List ℕ) (j : Fin (ws.length + 1)) :
    ((packingJobs p B ws).get (finCongr (length_packingJobs p B ws).symm j)).length =
      jobLength (2 * (p * B)) ws.get j := by
  change ((packingJobs p B ws)[j.val]'(by rw [length_packingJobs]; exact j.isLt)).length = _
  cases j using Fin.cases <;> simp [packingJobs, jobLength]

-- Dependent operations in the instance are indexed here by their row and position.
private def rows (p B : ℕ) (ws : List ℕ) :
    ((j : Fin (ws.length + 1)) × Fin (jobLength (2 * (p * B)) ws.get j)) ≃
      Operation (packingInstance p B ws).1 :=
  Equiv.sigmaCongr (finCongr (length_packingJobs p B ws).symm) fun j =>
    finCongr (row_length p B ws j).symm

private lemma rows_get (p B : ℕ) (ws : List ℕ) (j : Fin (ws.length + 1))
    (k : Fin (jobLength (2 * (p * B)) ws.get j)) :
    (((packingInstance p B ws).1.2.1.get (rows p B ws ⟨j, k⟩).1).get
      (rows p B ws ⟨j, k⟩).2) = (1, [machine B ws.get j k]) := by
  change ((packingJobs p B ws)[j.val]'(by
    rw [length_packingJobs]; exact j.isLt))[k.val]'(by
      have := (rows p B ws ⟨j, k⟩).2.isLt
      exact this) = (1, [machine B ws.get j k])
  cases j using Fin.cases <;> simp [packingJobs, machine, List.get_eq_getElem]

private lemma strict_of_next {m : ℕ} (f : Fin m → ℕ)
    (h : ∀ i j, j.val = i.val + 1 → f i < f j) : StrictMono f := by
  cases m with
  | zero => exact fun i => Fin.elim0 i
  | succ m => exact Fin.strictMono_iff_lt_succ.mpr fun i => h i.castSucc i.succ rfl

private lemma bounded_of_last {m H : ℕ} (f : Fin m → ℕ) (h : Monotone f)
    (last : ∀ k : Fin m, k.val + 1 = m → f k < H) (i : Fin m) : f i < H := by
  let k : Fin m := ⟨m - 1, by have := i.isLt; omega⟩
  exact (h (show i ≤ k from by have := i.isLt; change i.val ≤ m - 1; omega)).trans_lt
    (last k (by have := i.isLt; dsimp [k]; omega))

private def RowSchedule {n : ℕ} (p B : ℕ) (w : Fin n → ℕ) : Prop :=
  ∃ s : (j : Fin (n + 1)) → Fin (jobLength (2 * (p * B)) w j) → Fin (2 * (p * B)),
    (∀ j, StrictMono (s j)) ∧
    ∀ j k j' k', s j k = s j' k' → machine B w j k = machine B w j' k' →
      (⟨j, k⟩ : (r : Fin (n + 1)) × Fin (jobLength (2 * (p * B)) w r)) = ⟨j', k'⟩

private lemma rowSchedule_iff (p B : ℕ) (ws : List ℕ)
    (pos : ∀ w ∈ ws, 0 < w) (horizon : 0 < p * B) :
    MultiPurposeUnitJobShopWeightedTardinessFeasible (packingInstance p B ws) ↔
      RowSchedule p B ws.get := by
  let e := rows p B ws
  let H := 2 * (p * B)
  let L := jobLength H ws.get
  let job (j : Fin (ws.length + 1)) := (finCongr (length_packingJobs p B ws).symm) j
  have eligible_eq (j : Fin (ws.length + 1)) (k : Fin (L j)) :
      eligible (packingInstance p B ws).1 (e ⟨j, k⟩) = [machine B ws.get j k] :=
    congrArg Prod.snd (rows_get p B ws j k)
  have length_eq (j : Fin (ws.length + 1)) (k : Fin (L j)) :
      opLength (packingInstance p B ws).1 (e ⟨j, k⟩) = 1 :=
    congrArg Prod.fst (rows_get p B ws j k)
  have due (j : Fin (packingJobs p B ws).length) :
      (List.replicate (packingJobs p B ws).length (H, 1)).getD j.val (0, 0) = (H, 1) := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_replicate]
  have position (j : Fin (ws.length + 1)) (k : Fin (L j)) :
      (e ⟨j, k⟩).2.val = k.val := rfl
  have len (j : Fin (ws.length + 1)) :
      ((packingJobs p B ws).get (job j)).length = L j := row_length p B ws j
  constructor
  · rintro ⟨a, s, ⟨ha, hs, hc⟩, C, hend, hsum⟩
    have ha' (j : Fin (ws.length + 1)) (k : Fin (L j)) :
        a (e ⟨j, k⟩) = machine B ws.get j k := by
      simpa only [eligible_eq, List.mem_singleton] using ha (e ⟨j, k⟩)
    have hd (j : Fin (packingJobs p B ws).length) : C j ≤ H := by
      have h := Finset.single_le_sum
        (f := fun j : Fin (packingJobs p B ws).length =>
          ((List.replicate (packingJobs p B ws).length (H, 1)).getD j.val (0, 0)).2 *
          (C j - ((List.replicate (packingJobs p B ws).length (H, 1)).getD j.val (0, 0)).1))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have hb := h.trans hsum
      simp only [due, one_mul] at hb
      exact Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero hb)
    have mono (j : Fin (ws.length + 1)) : StrictMono (fun k : Fin (L j) => s (e ⟨j, k⟩)) := by
      apply strict_of_next
      intro k k' he
      have h := hc (job j) (e ⟨j, k⟩).2 (e ⟨j, k'⟩).2 he
      change s (e ⟨j, k⟩) + opLength _ (e ⟨j, k⟩) ≤ s (e ⟨j, k'⟩) at h
      rw [length_eq] at h
      exact h
    have small (j : Fin (ws.length + 1)) (k : Fin (L j)) : s (e ⟨j, k⟩) < H := by
      apply bounded_of_last (fun k : Fin (L j) => s (e ⟨j, k⟩)) (mono j).monotone _ k
      intro l hl
      have hlast : (e ⟨j, l⟩).2.val + 1 = ((packingJobs p B ws).get (job j)).length := by
        rw [position, len]
        exact hl
      have hj := hend (job j) (e ⟨j, l⟩).2 hlast
      change C (job j) = s (e ⟨j, l⟩) + opLength _ (e ⟨j, l⟩) at hj
      rw [length_eq] at hj
      have := hd (job j)
      omega
    refine ⟨fun j k => ⟨s (e ⟨j, k⟩), small j k⟩, fun j _ _ h => mono j h, ?_⟩
    intro j k j' k' ht hm
    by_contra hn
    have sep := hs (e ⟨j, k⟩) (e ⟨j', k'⟩) (fun h => hn (e.injective h))
      (by rw [ha' j k, ha' j' k', hm])
      (by rw [length_eq j k]; decide) (by rw [length_eq j' k']; decide)
    rw [length_eq j k, length_eq j' k'] at sep
    have eq := congrArg Fin.val ht
    dsimp at eq
    omega
  · rintro ⟨s, hmono, hsep⟩
    let a (t : Operation (packingInstance p B ws).1) :=
      machine B ws.get (e.symm t).1 (e.symm t).2
    let σ (t : Operation (packingInstance p B ws).1) := (s (e.symm t).1 (e.symm t).2).val
    have at_row (j : Fin (ws.length + 1)) (k : Fin (L j)) :
        a (e ⟨j, k⟩) = machine B ws.get j k ∧ σ (e ⟨j, k⟩) = (s j k).val := by
      have inv := e.symm_apply_apply ⟨j, k⟩
      exact ⟨congrArg (fun y => machine B ws.get y.1 y.2) inv,
        congrArg (fun y => (s y.1 y.2).val) inv⟩
    have deadline (j : Fin (packingJobs p B ws).length) :
        0 < ((packingJobs p B ws).get j).length := by
      obtain ⟨r, rfl⟩ := (finCongr (length_packingJobs p B ws).symm).surjective j
      change 0 < ((packingJobs p B ws).get (job r)).length
      rw [len]
      cases r using Fin.cases
      · change 0 < 2 * (p * B)
        omega
      · rename_i r
        have := pos _ (ws.get_mem r)
        change 0 < 2 * ws.get r
        omega
    let C (j : Fin (packingJobs p B ws).length) :=
      σ ⟨j, ⟨_, Nat.sub_lt (deadline j) (by decide : 0 < 1)⟩⟩ + 1
    have unit (t : Operation (packingInstance p B ws).1) :
        opLength (packingInstance p B ws).1 t = 1 := by
      obtain ⟨⟨j, k⟩, rfl⟩ := e.surjective t
      exact length_eq j k
    refine ⟨a, σ, ⟨?_, ?_, ?_⟩, C, ?_, ?_⟩
    · intro t
      obtain ⟨⟨j, k⟩, rfl⟩ := e.surjective t
      rw [eligible_eq, (at_row j k).1]
      exact List.mem_singleton_self _
    · intro t u hne hm _ _
      obtain ⟨⟨j, k⟩, rfl⟩ := e.surjective t
      obtain ⟨⟨j', k'⟩, rfl⟩ := e.surjective u
      rw [(at_row j k).1, (at_row j' k').1] at hm
      rw [unit, unit, (at_row j k).2, (at_row j' k').2]
      have h : (s j k).val ≠ (s j' k').val :=
        fun eq => hne (congrArg e (hsep j k j' k' (Fin.ext eq) hm))
      omega
    · intro j
      obtain ⟨r, rfl⟩ := (finCongr (length_packingJobs p B ws).symm).surjective j
      intro k l he
      let k' : Fin (L r) := finCongr (len r) k
      let l' : Fin (L r) := finCongr (len r) l
      change σ (e ⟨r, k'⟩) + opLength _ (e ⟨r, k'⟩) ≤ σ (e ⟨r, l'⟩)
      rw [unit, (at_row r k').2, (at_row r l').2]
      exact hmono r (show k'.val < l'.val by change k.val < l.val; omega)
    · intro j k hk
      rw [unit]
      change k.val + 1 = ((packingJobs p B ws).get j).length at hk
      have he : (⟨((packingJobs p B ws).get j).length - 1,
          Nat.sub_lt (deadline j) (by decide : 0 < 1)⟩ : Fin ((packingJobs p B ws).get j).length) =
          k := Fin.ext (by dsimp; omega)
      exact congrArg (fun i : Fin ((packingJobs p B ws).get j).length => σ ⟨j, i⟩ + 1) he
    · have small (j : Fin (packingJobs p B ws).length) : C j ≤ H := by
        have := (s (e.symm ⟨j, ⟨_, Nat.sub_lt (deadline j) (by decide : 0 < 1)⟩⟩).1
          (e.symm ⟨j, ⟨_, Nat.sub_lt (deadline j) (by decide : 0 < 1)⟩⟩).2).isLt
        exact this
      change (∑ j : Fin (packingJobs p B ws).length,
        ((List.replicate (packingJobs p B ws).length (H, 1)).getD j.val (0, 0)).2 *
        (C j - ((List.replicate (packingJobs p B ws).length (H, 1)).getD j.val (0, 0)).1)) ≤ 0
      simp only [due, one_mul, Nat.sub_eq_zero_of_le (small _), sum_const_zero, le_refl]

private def EqualPacking {n : ℕ} (p B : ℕ) (w : Fin n → ℕ) : Prop :=
  ∃ bin : Fin n → Fin p, ∀ b : Fin p, ∑ j ∈ univ.filter (fun j => bin j = b), w j = B

private lemma phase_data {p B : ℕ} (hB : 0 < B) (t : Fin (2 * (p * B))) :
    t.val / B / 2 < p ∧ t.val % B < B := by
  have h : t.val / B < 2 * p :=
    (Nat.div_lt_iff_lt_mul hB).2 (by simp [Nat.mul_assoc])
  exact ⟨by omega, Nat.mod_lt _ hB⟩

private def cell {p B : ℕ} (hB : 0 < B) (t : Fin (2 * (p * B))) : Fin p × Fin B :=
  (⟨t.val / B / 2, (phase_data hB t).1⟩, ⟨t.val % B, (phase_data hB t).2⟩)

private lemma cell_injective_on_phase {p B : ℕ} (hB : 0 < B)
    {t u : Fin (2 * (p * B))} (hc : cell hB t = cell hB u)
    (hp : slotMachine B t = slotMachine B u) : t = u := by
  have h₁ : t.val / B / 2 = u.val / B / 2 :=
    congrArg (fun x : Fin p × Fin B => x.1.val) hc
  have h₂ : t.val % B = u.val % B :=
    congrArg (fun x : Fin p × Fin B => x.2.val) hc
  have hpar : t.val / B % 2 = u.val / B % 2 := by
    unfold slotMachine at hp
    split at hp <;> split at hp <;> omega
  have hdiv : t.val / B = u.val / B := by omega
  apply Fin.ext
  have ht := Nat.div_add_mod t.val B
  have hu := Nat.div_add_mod u.val B
  rw [hdiv, h₂] at ht
  exact ht.symm.trans hu

private lemma rowSchedule_to_packing {n p B : ℕ} {w : Fin n → ℕ}
    (hB : 0 < B) (pos : ∀ j, 0 < w j) (total : ∑ j, w j = p * B) :
    RowSchedule p B w → EqualPacking p B w := by
  rintro ⟨s, mono, sep⟩
  let e : Fin (2 * (p * B)) → Fin (jobLength (2 * (p * B)) w 0) :=
    finCongr (by simp [jobLength])
  have clock : ∀ k : Fin (2 * (p * B)), s 0 (e k) = k := by
    let f (k : Fin (2 * (p * B))) := s 0 (e k)
    have hmono : StrictMono f := fun i j h => mono 0 h
    have lower (k : ℕ) (hk : k < 2 * (p * B)) : k ≤ (f ⟨k, hk⟩).val := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hk' : k < 2 * (p * B) := by omega
        have h := hmono (show (⟨k, hk'⟩ : Fin (2 * (p * B))) < ⟨k + 1, hk⟩ from
          Nat.lt_succ_self k)
        exact (Nat.succ_le_succ (ih hk')).trans (Nat.succ_le_of_lt h)
    let perm := Equiv.ofBijective f (by
      exact ⟨hmono.injective, Finite.surjective_of_injective hmono.injective⟩)
    have sums : ∑ k : Fin (2 * (p * B)), k.val = ∑ k, (f k).val :=
      (Fintype.sum_equiv perm (fun k => (f k).val) (fun k => k.val) (fun _ => rfl)).symm
    intro k
    change f k = k
    apply Fin.ext
    by_contra h
    exact (sum_lt_sum (fun i _ => lower i.val i.isLt)
      ⟨k, mem_univ k, lt_of_le_of_ne (lower k.val k.isLt) (Ne.symm h)⟩).ne sums
  let D := (j : Fin n) × Fin (w j)
  let a (d : D) : Fin (jobLength (2 * (p * B)) w d.1.succ) :=
    ⟨d.2.val, by have := d.2.isLt; simp [jobLength]; omega⟩
  let b (d : D) : Fin (jobLength (2 * (p * B)) w d.1.succ) :=
    ⟨w d.1 + d.2.val, by have := d.2.isLt; simp [jobLength]; omega⟩
  let t (d : D) := s d.1.succ (a d)
  let u (d : D) := s d.1.succ (b d)
  have ma (d : D) : machine B w d.1.succ (a d) = 2 := by
    simp [machine, a, itemMachine, d.2.isLt]
  have mb (d : D) : machine B w d.1.succ (b d) = 1 := by
    simp [machine, b, itemMachine]
  have clock_ne {j : Fin n} (k : Fin (jobLength (2 * (p * B)) w j.succ)) :
      slotMachine B (s j.succ k) ≠ machine B w j.succ k := by
    intro hm
    have h := sep 0 (e (s j.succ k)) j.succ k (clock _) hm
    exact Fin.succ_ne_zero j (congrArg Sigma.fst h).symm
  have pa (d : D) : slotMachine B (t d) = 1 := by
    have h := clock_ne (a d)
    rw [ma] at h
    unfold t
    unfold slotMachine at h ⊢
    split <;> simp_all
  have pb (d : D) : slotMachine B (u d) = 2 := by
    have h := clock_ne (b d)
    rw [mb] at h
    unfold u
    unfold slotMachine at h ⊢
    split <;> simp_all
  have inj {v : D → Fin (2 * (p * B))}
      (h : ∀ d d', v d = v d' → d = d') (c : ℕ)
      (hc : ∀ d, slotMachine B (v d) = c) :
      Function.Injective (fun d => cell hB (v d)) :=
    fun d d' he => h d d' (cell_injective_on_phase hB he ((hc d).trans (hc d').symm))
  have sa : Function.Injective (fun d : D => ⟨d.1.succ, a d⟩ :
      D → (j : Fin (n + 1)) × Fin (jobLength (2 * (p * B)) w j)) := by
    rintro ⟨j, k⟩ ⟨j', k'⟩ h
    have hj : j = j' := Fin.succ_injective _ (congrArg Sigma.fst h)
    subst j'
    have hk : k.val = k'.val :=
      congrArg (fun x : (j : Fin (n + 1)) × Fin (jobLength (2 * (p * B)) w j) => x.2.val) h
    rw [Fin.ext hk]
  have sb : Function.Injective (fun d : D => ⟨d.1.succ, b d⟩ :
      D → (j : Fin (n + 1)) × Fin (jobLength (2 * (p * B)) w j)) := by
    rintro ⟨j, k⟩ ⟨j', k'⟩ h
    have hj : j = j' := Fin.succ_injective _ (congrArg Sigma.fst h)
    subst j'
    have hk : w j + k.val = w j + k'.val :=
      congrArg (fun x : (j : Fin (n + 1)) × Fin (jobLength (2 * (p * B)) w j) => x.2.val) h
    rw [Fin.ext (Nat.add_left_cancel hk)]
  have ia := inj (v := t) (fun d d' h => sa (sep _ _ _ _ h ((ma d).trans (ma d').symm))) 1 pa
  have ib := inj (v := u) (fun d d' h => sb (sep _ _ _ _ h ((mb d).trans (mb d').symm))) 2 pb
  have cardD : Fintype.card D = Fintype.card (Fin p × Fin B) := by
    simp [D, Fintype.card_sigma, total]
  let ea := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨ia, cardD⟩)
  let eb := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨ib, cardD⟩)
  have le_all (j : Fin n) (k l : Fin (w j)) :
      (ea ⟨j, k⟩).1 ≤ (eb ⟨j, l⟩).1 := by
    have hk := k.isLt
    have h := mono j.succ (show a ⟨j, k⟩ < b ⟨j, l⟩ by change k.val < w j + l.val; omega)
    change (t ⟨j, k⟩).val / B / 2 ≤ (u ⟨j, l⟩).val / B / 2
    exact Nat.div_le_div_right (Nat.div_le_div_right h.le)
  have sums : ∑ d, (ea d).1.val = ∑ d, (eb d).1.val := by
    have h (e : D ≃ Fin p × Fin B) :
        ∑ d, (e d).1.val = ∑ c : Fin p × Fin B, c.1.val :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    exact (h ea).trans (h eb).symm
  have eq (d : D) : (ea d).1 = (eb d).1 := by
    apply Fin.ext
    by_contra! hn
    have h : ∑ d, (ea d).1.val < ∑ d, (eb d).1.val :=
      sum_lt_sum (fun d _ => le_all d.1 d.2 d.2)
        ⟨d, mem_univ _, lt_of_le_of_ne (le_all d.1 d.2 d.2) hn⟩
    exact h.ne sums
  let bin (j : Fin n) := (ea ⟨j, ⟨0, pos j⟩⟩).1
  have bin_eq (d : D) : (ea d).1 = bin d.1 :=
    le_antisymm ((le_all d.1 d.2 ⟨0, pos d.1⟩).trans (eq _).ge)
      ((le_all d.1 ⟨0, pos d.1⟩ d.2).trans (eq d).ge)
  refine ⟨bin, fun v => ?_⟩
  have hv : ∑ d : D, (if (ea d).1 = v then 1 else 0 : ℕ) =
      ∑ c : Fin p × Fin B, (if c.1 = v then 1 else 0 : ℕ) :=
    Fintype.sum_equiv ea _ _ (fun _ => rfl)
  change (∑ d : (j : Fin n) × Fin (w j), _) = _ at hv
  rw [Fintype.sum_sigma, Fintype.sum_prod_type] at hv
  have count (m : ℕ) (c : Fin p) :
      (∑ _ : Fin m, (if c = v then 1 else 0 : ℕ)) = if c = v then m else 0 := by
    by_cases h : c = v <;> simp [h]
  simp only [bin_eq, count] at hv
  rw [sum_ite_eq', ite_eq_left (mem_univ v)] at hv
  rwa [sum_filter]

private lemma packing_to_rowSchedule {n p B : ℕ} {w : Fin n → ℕ} (hB : 0 < B) :
    EqualPacking p B w → RowSchedule p B w := by
  rintro ⟨bin, filled⟩
  let earlier (j : Fin n) := univ.filter fun i => bin i = bin j ∧ i < j
  let offset (j : Fin n) := ∑ i ∈ earlier j, w i
  have through (j : Fin n) : offset j + w j = ∑ i ∈ insert j (earlier j), w i := by
    rw [sum_insert (by simp [earlier])]
    exact Nat.add_comm _ _
  have offsets (j : Fin n) : offset j + w j ≤ B := by
    rw [through, ← filled (bin j)]
    apply sum_le_sum_of_subset
    intro i hi
    rcases mem_insert.mp hi with rfl | h
    · simp
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1⟩
  have precedes {i j : Fin n} (hb : bin i = bin j) (hij : i < j) :
      offset i + w i ≤ offset j := by
    rw [through]
    apply sum_le_sum_of_subset
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact mem_filter.mpr ⟨mem_univ _, hb, hij⟩
    · obtain ⟨_, hc, hxi⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_univ _, hc.trans hb, hxi.trans hij⟩
  let start (j : Fin n) (k : ℕ) :=
    if k < w j then (2 * (bin j).val) * B + (offset j + k)
    else (2 * (bin j).val + 1) * B + (offset j + (k - w j))
  have subslot (j : Fin n) (k : ℕ) (hk : k < 2 * w j) :
      offset j + (if k < w j then k else k - w j) < B := by
    have := offsets j
    split <;> omega
  have start_lt (j : Fin n) (k : ℕ) (hk : k < 2 * w j) : start j k < 2 * (p * B) := by
    have b := (bin j).isLt
    have h := subslot j k hk
    have hb := Nat.mul_le_mul_right B (show 2 * (bin j).val + 2 ≤ 2 * p by omega)
    unfold start
    split_ifs at h ⊢ <;> nlinarith
  let s : (j : Fin (n + 1)) → Fin (jobLength (2 * (p * B)) w j) → Fin (2 * (p * B)) :=
    Fin.cons (α := fun j => Fin (jobLength (2 * (p * B)) w j) → Fin (2 * (p * B)))
      (fun k => ⟨k.val, by simpa [jobLength] using k.isLt⟩)
      (fun j k => ⟨start j k, start_lt j k (by simpa [jobLength] using k.isLt)⟩)
  have phase (j : Fin n) (k : Fin (jobLength (2 * (p * B)) w j.succ)) :
      (start j k.val) / B = 2 * (bin j).val + (if k.val < w j then 0 else 1) := by
    have h := subslot j k.val (by simpa [jobLength] using k.isLt)
    unfold start
    split_ifs at h ⊢ with hc <;>
      rw [Nat.mul_comm _ B, Nat.mul_add_div hB, Nat.div_eq_of_lt h, add_zero]
  have complementary (j : Fin n) (k : Fin (jobLength (2 * (p * B)) w j.succ)) :
      slotMachine B (start j k) ≠ machine B w j.succ k := by
    simp only [slotMachine, phase, machine, Fin.cons_succ, itemMachine]
    split <;> simp_all
  have strict (j) : StrictMono (s j) := by
    cases j using Fin.cases
    · exact fun _ _ h => h
    · rename_i j
      intro k l h
      change start j k.val < start j l.val
      have hkl : k.val < l.val := h
      have off := offsets j
      unfold start
      simp only [Nat.add_mul, one_mul]
      split_ifs <;> omega
  refine ⟨s, strict, ?_⟩
  · intro j k j' k' ht hm
    cases j using Fin.cases <;> cases j' using Fin.cases
    · exact congrArg (Sigma.mk 0) (Fin.ext (congrArg Fin.val ht))
    · rename_i j'
      have he : k.val = start j' k'.val := congrArg Fin.val ht
      change slotMachine B k.val = machine B w j'.succ k'.val at hm
      rw [he] at hm
      exact (complementary j' k' hm).elim
    · rename_i j
      have he : start j k.val = k'.val := congrArg Fin.val ht
      change machine B w j.succ k.val = slotMachine B k'.val at hm
      rw [← he] at hm
      exact (complementary j k hm.symm).elim
    · rename_i j j'
      have he : start j k.val = start j' k'.val := congrArg Fin.val ht
      have hp := congrArg (· / B) he
      rw [phase, phase] at hp
      have hb : bin j = bin j' := Fin.ext (by split at hp <;> split at hp <;> omega)
      have hk : k.val < 2 * w j := by simpa [jobLength] using k.isLt
      have hk' : k'.val < 2 * w j' := by simpa [jobLength] using k'.isLt
      rcases lt_trichotomy j j' with hj | rfl | hj
      · have off := precedes hb hj
        unfold start at he
        rw [hb] at he hp
        split_ifs at he hp <;> omega
      · exact congrArg (Sigma.mk j.succ) ((strict _).injective ht)
      · have off := precedes hb.symm hj
        unfold start at he
        rw [hb] at he hp
        split_ifs at he hp <;> omega

private lemma packing_feasible_iff (p B : ℕ) (ws : List ℕ)
    (horizon : 0 < p * B) (pos : ∀ w ∈ ws, 0 < w) (total : ws.sum = p * B) :
    MultiPurposeUnitJobShopWeightedTardinessFeasible (packingInstance p B ws) ↔
      EqualPacking p B ws.get := by
  have hB : 0 < B := by
    by_contra! hb
    have : B = 0 := by omega
    simp [this] at horizon
  rw [rowSchedule_iff p B ws pos horizon]
  exact ⟨rowSchedule_to_packing hB (fun j => pos _ (ws.get_mem j))
    ((Fin.sum_univ_getElem ws).trans total), packing_to_rowSchedule hB⟩

open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal (ExactFourBin)

private def paddedItems (B : ℕ) (ws : List ℕ) : List ℕ :=
  ws.map (fun w => w + (B + 1))

private lemma padded_eq_exactFourBin (p B : ℕ) (ws : List ℕ) (len : ws.length = 4 * p) :
    EqualPacking p (5 * B + 4) (paddedItems B ws).get ↔ ExactFourBin p B ws := by
  classical
  let e : Fin ws.length ≃ Fin (paddedItems B ws).length :=
    finCongr (by simp [paddedItems])
  have get (j : Fin ws.length) : (paddedItems B ws).get (e j) = ws.get j + (B + 1) := by
    change (paddedItems B ws)[j.val]'(by simp [paddedItems]) = _
    simp [paddedItems]
  have sum (bin : Fin ws.length → Fin p) (b : Fin p) :
      ∑ j ∈ univ.filter (fun j => bin (e.symm j) = b), (paddedItems B ws).get j =
        (∑ j ∈ univ.filter (fun j => bin j = b), ws.get j) +
          (univ.filter (fun j => bin j = b)).card * (B + 1) := by
    simp only [sum_filter]
    rw [← Fintype.sum_equiv e
      (fun j => if bin j = b then (paddedItems B ws).get (e j) else 0) _ (by simp)]
    simp only [get, ← sum_filter]
    rw [sum_add_distrib, sum_const, smul_eq_mul]
  constructor
  · rintro ⟨bin', h⟩
    let bin := bin' ∘ e
    let S (b : Fin p) := univ.filter fun j => bin j = b
    have budget (b : Fin p) : (∑ j ∈ S b, ws.get j) + (S b).card * (B + 1) = 5 * B + 4 := by
      rw [← sum bin b]
      simpa [bin, Function.comp_def] using h b
    have cap (b : Fin p) : (S b).card ≤ 4 := by
      by_contra! ht
      have h' := Nat.mul_le_mul_right (B + 1) (show 5 ≤ (S b).card by omega)
      have := budget b
      omega
    have sum_card : ∑ b : Fin p, (S b).card = 4 * p := by
      simp only [S, Finset.card_eq_sum_ones]
      rw [Finset.sum_fiberwise_of_maps_to (g := bin) (fun _ _ => mem_univ _)]
      simp [len]
    have full (b : Fin p) : (S b).card = 4 := by
      by_contra hn
      have hlt : (S b).card < 4 := lt_of_le_of_ne (cap b) hn
      have h' := Finset.sum_lt_sum (fun b _ => cap b) ⟨b, mem_univ b, hlt⟩
      rw [sum_card] at h'
      simp [Nat.mul_comm] at h'
    refine ⟨bin, full, fun b => ?_⟩
    change (∑ j ∈ S b, ws.get j) = B
    have h := budget b
    rw [full b] at h
    omega
  · rintro ⟨bin, hcard, hload⟩
    refine ⟨bin ∘ e.symm, fun b => ?_⟩
    change ∑ j ∈ univ.filter (fun j => bin (e.symm j) = b), (paddedItems B ws).get j = _
    rw [sum, hcard b, hload b]
    omega

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding
open PolyRaw (const comp fst snd pair listMap listFlatMap length)
open PolyRaw (natAdd natSub natMul natDiv)
open BinaryNatArith (natMod_raw)

private abbrev UnaryPacking := List Bool × List Bool × List (List Bool)

private def fromUnary (x : UnaryPacking) : MultiPurposeUnitJobShopWeightedTardinessInstance :=
  packingInstance x.1.length x.2.1.length (x.2.2.map List.length)

private lemma raw_unaryPacking : PolyRaw fromUnary := by
  let p (x : UnaryPacking) := x.1.length
  let B (x : UnaryPacking) := x.2.1.length
  let h (x : UnaryPacking) := 2 * (p x * B x)
  let clock (x : UnaryPacking) :=
    (List.range (h x)).map (fun k => ((1 : ℕ), [slotMachine (B x) k]))
  let makeItem (u : List Bool) :=
    (List.range (2 * u.length)).map (fun k => ((1 : ℕ), [itemMachine u.length k]))
  let jobs (x : UnaryPacking) := clock x :: x.2.2.map makeItem
  have pp : PolyRaw p := comp fst length
  have pB : PolyRaw B := comp (comp snd fst) length
  have ph : PolyRaw h := natMul (const 2) (natMul pp pB)
  have bh (x : UnaryPacking) : h x ≤ (2 * Polynomial.X ^ 2).eval (bitEncode x).length := by
    have h₁ := PolyRaw.length_le_encode_list x.1
    have h₂ := PolyRaw.length_le_encode_list x.2.1
    simp only [PolyRaw.encode_prod, List.length_append, length_delimit] at *
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    apply Nat.mul_le_mul_left
    rw [pow_two]
    exact Nat.mul_le_mul (by dsimp [p]; omega) (by dsimp [B]; omega)
  have clockRaw : PolyRaw clock := by
    apply listMap (PolyRaw.range ph _ bh)
    have d := natDiv (snd : PolyRaw (Prod.snd : UnaryPacking × ℕ → ℕ)) (comp fst pB)
    have r := comp (pair d (const 2)) (natMod_raw : PolyRaw (fun p : ℕ × ℕ => p.1 % p.2))
    refine pair (const 1) (PolyRaw.singleton
      ((PolyRaw.ite (comp (pair r (const 0)) PolyRaw.natEq) (const 1) (const 2)).congr ?_))
    intro x
    simp [slotMachine, B]
  have itemRaw : PolyRaw makeItem := by
    have cap := natMul (const 2) (length : PolyRaw (@List.length Bool))
    apply listMap (PolyRaw.range cap (2 * Polynomial.X) fun u => by
      simpa only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
        using Nat.mul_le_mul_left 2 (PolyRaw.length_le_encode_list u))
    refine pair (const 1) (PolyRaw.singleton ((PolyRaw.ite
      (comp (pair snd (comp fst length)) PolyRaw.natLt) (const 2) (const 1)).congr ?_))
    intro x
    simp [itemMachine]
  have jobsRaw : PolyRaw jobs := PolyRaw.cons clockRaw
    (listMap (comp snd snd) (comp snd itemRaw))
  have dueDates := listMap (f := fun x _ => (h x, (1 : ℕ)))
    (comp jobsRaw PolyRaw.rangeLength)
    (pair (comp fst ph) (const (1 : ℕ)))
  refine (pair (pair (const 2) (pair jobsRaw (const 0))) dueDates).congr (fun x => ?_)
  have ofFn {α : Type} {k : ℕ} (f : ℕ → α) :
      (List.range k).map f = List.ofFn (fun i : Fin k => f i) := by
    apply List.ext_getElem <;> simp
  have ej : jobs x = packingJobs (p x) (B x) (x.2.2.map List.length) := by
    simp [jobs, clock, makeItem, packingJobs, List.map_map, ofFn, h, Function.comp_def]
  change ((2, jobs x, 0), (List.range (jobs x).length).map (fun _ => (h x, 1))) = _
  rw [ej, List.map_const', List.length_range, fromUnary, packingInstance]

open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
  (dummyRank freeTriples passTriples absorbTriples portTriples colorTriples colorItems
    colorable_iff_threeDM threeDM_iff_exactFourBin binVal binTarget
    fourBinItems_length_and_pos fourBinItems_sum xItems yItems zItems tItems)

-- Compare coordinate counts by summing an arbitrary cost over the coordinate lists.
private lemma sum_list_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, sum_range_succ]

private lemma sum_list_flatMap {α β : Type} (xs : List α) (ys : α → List β) (f : β → ℕ) :
    ((xs.flatMap ys).map f).sum = (xs.map fun x => ((ys x).map f).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private lemma count_list (xs : List (ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ → ℕ) (i : ℕ) :
    (xs.filter (fun t => decide (c t = i))).length =
      (xs.map (fun t => if c t = i then 1 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : c x = i <;> simp [h, ih, Nat.add_comm]

private lemma sum_grid (a b : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range a, ∑ j ∈ range b, f (i * b + j)) = ∑ k ∈ range (a * b), f k := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

private lemma sum_rotate (m : ℕ) (f : ℕ → ℕ) :
    (∑ e ∈ range m, f ((e + 1) % m)) = ∑ e ∈ range m, f e := by
  cases m with
  | zero => simp
  | succ m =>
    rw [sum_range_succ, sum_range_succ' f, Nat.mod_self]
    congr 1
    apply sum_congr rfl
    intro e he
    rw [Nat.mod_eq_of_lt (by have := mem_range.mp he; omega)]

private def portRank (u v k : ℕ) : ℕ :=
  if k = u then 0 else if k = v then 1 else 3 + dummyRank u v k

private lemma portRank_perm {n u v : ℕ} (hu : u < n) (hv : v < n) (hn : u ≠ v) :
    (range n).image (portRank u v) = (range (n + 1)).erase 2 ∧
      Set.InjOn (portRank u v) (range n) := by
  have hlt {k : ℕ} (hk : k < n) (hku : k ≠ u) (hkv : k ≠ v) :
      dummyRank u v k < n - 2 := by
    unfold dummyRank
    split_ifs <;> omega
  have hi : Set.InjOn (portRank u v) (range n) := by
    intro a ha b hb he
    unfold portRank at he
    split_ifs at he <;> try omega
    unfold dummyRank at he
    split_ifs at he <;> omega
  refine ⟨eq_of_subset_of_card_le ?_ ?_, hi⟩
  · intro k hk
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hk
    have ht := mem_range.mp hr
    unfold portRank
    rw [mem_erase, mem_range]
    split_ifs with h₁ h₂
    · omega
    · omega
    · have := hlt ht h₁ h₂
      omega
  · rw [card_image_of_injOn hi, card_erase_of_mem (mem_range.mpr (by omega)), card_range,
      card_range]
    omega

private lemma sum_port {n u v : ℕ} (hu : u < n) (hv : v < n) (hne : u ≠ v)
    (f : ℕ → ℕ) :
    (∑ k ∈ range n, f (portRank u v k)) + f 2 = ∑ r ∈ range (n + 1), f r := by
  obtain ⟨hi, hj⟩ := portRank_perm hu hv hne
  rw [← sum_image hj, hi, sum_erase_add _ _ (mem_range.mpr (by omega))]


private lemma color_coordinates (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n)
    (hedge : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (f : ℕ → ℕ) :
    let m := es.length
    let A := 3 * n * m
    let low := ∑ i ∈ range A, f i
    let high := ∑ i ∈ range ((n + 1) * m), f (A + i)
    ((colorTriples n es).map (fun t => f t.1)).sum = 2 * low + 3 * high ∧
    ((colorTriples n es).map (fun t => f t.2.1)).sum = 2 * low + 3 * high ∧
    ((colorTriples n es).map (fun t => f t.2.2)).sum = 2 * low + 3 * high := by
  let m := es.length
  let A := 3 * n * m
  let low := ∑ i ∈ range A, f i
  let high := ∑ i ∈ range ((n + 1) * m), f (A + i)
  let X (e v c : ℕ) := 3 * (e * n + v) + c
  let Y (e r : ℕ) := A + e * (n + 1) + r
  let uv (e : ℕ) := es.getD e (0, 0)
  let P (e v : ℕ) := portRank (uv e).1 (uv e).2 v
  let G (c r : ℕ) := if r < 3 then c else r
  have hgood (e : ℕ) (he : e ∈ range m) :
      (uv e).1 < n ∧ (uv e).2 < n ∧ (uv e).1 ≠ (uv e).2 := by
    have hm := mem_range.mp he
    exact hedge _ (by dsimp only [uv]; rw [List.getD_eq_getElem _ _ hm]; exact List.getElem_mem hm)
  have grid : (∑ c ∈ range 3, ∑ e ∈ range m, ∑ v ∈ range n, f (X e v c)) = low := by
    rw [sum_comm]
    simp_rw [sum_comm (s := range 3) (t := range n)]
    dsimp only [X, low]
    simp_rw [Nat.mul_comm 3 (_ * n + _)]
    rw [sum_grid m n (fun i => ∑ c ∈ range 3, f (i * 3 + c)),
      sum_grid (m * n) 3 f]
    rw [show m * n * 3 = A by dsimp [A]; ring]
  have upper : (∑ e ∈ range m, ∑ r ∈ range (n + 1), f (Y e r)) = high := by
    simp only [Y, Nat.add_assoc]
    rw [sum_grid m (n + 1) (fun i => f (A + i))]
    simp [high, Nat.mul_comm]
  have shift (c : ℕ) :
      (∑ e ∈ range m, ∑ v ∈ range n, f (X ((e + 1) % m) v c)) =
        ∑ e ∈ range m, ∑ v ∈ range n, f (X e v c) :=
    sum_rotate m fun e => ∑ v ∈ range n, f (X e v c)
  have sum_colors (k : ℕ) : (∑ _ ∈ range 3, k) = 3 * k := by
    simp
  have joinX : (∑ c ∈ range 3, ∑ e ∈ range m, (f (Y e 2) +
        ∑ v ∈ range n, f (Y e (P e v)))) = 3 * high := by
    rw [← upper, ← sum_colors]
    apply sum_congr rfl
    intro c _
    apply sum_congr rfl
    intro e he
    obtain ⟨hu, hv, hne⟩ := hgood e he
    exact (Nat.add_comm _ _).trans (sum_port hu hv hne (f ∘ Y e))
  have joinY : (∑ c ∈ range 3, ∑ e ∈ range m, (f (Y e c) +
        ∑ v ∈ range n, f (Y e (G c (P e v))))) = 3 * high := by
    have E : (∑ c ∈ range 3, ∑ e ∈ range m, (f (Y e c) +
        ∑ v ∈ range n, f (Y e (G c (P e v))))) =
        ∑ c ∈ range 3, ∑ e ∈ range m, ∑ r ∈ range (n + 1), f (Y e (G c r)) := by
      apply sum_congr rfl
      intro c _
      apply sum_congr rfl
      intro e he
      obtain ⟨hu, hv, hne⟩ := hgood e he
      simpa [G, Nat.add_comm] using sum_port hu hv hne (fun r => f (Y e (G c r)))
    rw [E, sum_comm, ← upper, mul_sum]
    apply sum_congr rfl
    intro e _
    have split_range : n + 1 = 3 + (n - 2) := by omega
    simp_rw [split_range, sum_range_add, sum_add_distrib, mul_add]
    congr 1
    · have hc (c : ℕ) : (∑ r ∈ range 3, f (Y e (G c r))) = 3 * f (Y e c) := by
        rw [← sum_colors]
        apply sum_congr rfl
        intro r hr
        simp [G, mem_range.mp hr]
      simp_rw [hc, mul_sum]
    · rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro r _
      simp [G, show ¬ 3 + r < 3 by omega]
  have joinZ : (∑ c ∈ range 3, ∑ e ∈ range m,
      (f (Y e n) + ∑ v ∈ range n, f (Y e v))) = 3 * high := by
    rw [← upper, ← sum_colors]
    simp only [sum_range_succ, Nat.add_comm]
  have port (e v c : ℕ) :
      (if v = (uv e).1 then (Y e 0, Y e c, X e v c)
      else if v = (uv e).2 then (Y e 1, Y e c, X e v c)
      else (Y e (3 + dummyRank (uv e).1 (uv e).2 v),
        Y e (3 + dummyRank (uv e).1 (uv e).2 v), X e v c)) =
        (Y e (P e v), Y e (G c (P e v)), X e v c) := by
    unfold P portRank
    split_ifs <;> simp [G]
  have family (g : ℕ × ℕ × ℕ → ℕ) :
      ((colorTriples n es).map g).sum =
        ∑ c ∈ range 3, (((freeTriples n m c).map g).sum +
          ((passTriples n m c).map g).sum + ((absorbTriples n m c).map g).sum +
          ((portTriples n es c).map g).sum) := by
    simp only [colorTriples, List.map_append, List.sum_append, sum_range_succ, range_zero,
      sum_empty, zero_add, m]
    ring
  have port_sum (g : ℕ × ℕ × ℕ → ℕ) (c : ℕ) :
      ((portTriples n es c).map g).sum =
        ∑ e ∈ range m, ∑ v ∈ range n, g (Y e (P e v), Y e (G c (P e v)), X e v c) := by
    simp only [portTriples, sum_list_flatMap, List.map_map, Function.comp_def, sum_list_range]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    apply sum_congr rfl
    intro v _
    simpa only [Y, X, A, uv, m, Nat.add_zero, Nat.add_assoc] using congrArg g (port e v c)
  have free_sum (g : ℕ × ℕ × ℕ → ℕ) (c : ℕ) :
      ((freeTriples n m c).map g).sum = ∑ e ∈ range m, g (Y e 2, Y e c, Y e n) := by
    simp [freeTriples, Y, A, sum_list_range, List.map_map, Function.comp_def]
  have pass_sum (g : ℕ × ℕ × ℕ → ℕ) (c : ℕ) :
      ((passTriples n m c).map g).sum = ∑ e ∈ range m, ∑ v ∈ range n,
        g (X e v c, X e v c, Y e v) := by
    simp only [passTriples, sum_list_flatMap, List.map_map, Function.comp_def, sum_list_range,
      X, Y, A]
    rw [sum_comm]
  have absorb_sum (g : ℕ × ℕ × ℕ → ℕ) (c : ℕ) :
      ((absorbTriples n m c).map g).sum = ∑ e ∈ range m, ∑ v ∈ range n,
        g (X e v c, X ((e + 1) % m) v c, X e v c) := by
    simp only [absorbTriples, sum_list_flatMap, List.map_map, Function.comp_def, sum_list_range, X]
    rw [sum_comm]
  change _ = 2 * low + 3 * high ∧ _ = 2 * low + 3 * high ∧ _ = 2 * low + 3 * high
  have splitX := joinX
  have splitY := joinY
  have splitZ := joinZ
  simp only [sum_add_distrib] at splitX splitY splitZ
  refine ⟨?_, ?_, ?_⟩
  · simp only [family, free_sum, pass_sum, absorb_sum, port_sum, sum_add_distrib, grid]
    omega
  · simp only [family, free_sum, pass_sum, absorb_sum, port_sum, shift, sum_add_distrib, grid]
    omega
  · simp only [family, free_sum, pass_sum, absorb_sum, port_sum, sum_add_distrib, grid]
    omega

private lemma color_data (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n)
    (hedge : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    let q := (4 * n + 1) * es.length
    let cut := 3 * n * es.length
    let ts := colorTriples n es
    ts.length = 3 * q - cut ∧ (∀ t ∈ ts, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q) ∧
    (∀ i < q, (ts.filter (fun t => decide (t.1 = i))).length = if i < cut then 2 else 3) ∧
    (∀ i < q, (ts.filter (fun t => decide (t.2.1 = i))).length = if i < cut then 2 else 3) ∧
    (∀ i < q, (ts.filter (fun t => decide (t.2.2 = i))).length = if i < cut then 2 else 3) := by
  let q := (4 * n + 1) * es.length
  let cut := 3 * n * es.length
  let width := (n + 1) * es.length
  let ts := colorTriples n es
  have add : q = cut + width := by dsimp [q, cut, width]; ring
  have hist (i : ℕ) :
      let count := if i < cut then 2 else if i < q then 3 else 0
      (ts.filter (fun t => decide (t.1 = i))).length = count ∧
      (ts.filter (fun t => decide (t.2.1 = i))).length = count ∧
      (ts.filter (fun t => decide (t.2.2 = i))).length = count := by
    have low : (∑ x ∈ range cut, (if x = i then 1 else 0 : ℕ)) =
        if i < cut then 1 else 0 := by
      simp [Finset.sum_ite_eq', mem_range]
    have high : (∑ x ∈ range width, (if cut + x = i then 1 else 0 : ℕ)) =
        if cut ≤ i ∧ i < q then 1 else 0 := by
      by_cases h : cut ≤ i
      · have eq (x : ℕ) : cut + x = i ↔ x = i - cut := by omega
        simp only [eq, sum_ite_eq', mem_range, h, true_and]
        simp only [show i - cut < width ↔ i < q by omega]
      · have neq (x : ℕ) : cut + x ≠ i := by omega
        simp [neq, h]
    have e := color_coordinates n es hn hedge (fun x => if x = i then 1 else 0)
    change (_ = 2 * _ + 3 * _) ∧ (_ = 2 * _ + 3 * _) ∧ (_ = 2 * _ + 3 * _) at e
    rw [low, high] at e
    have combine : 2 * (if i < cut then 1 else 0) + 3 * (if cut ≤ i ∧ i < q then 1 else 0) =
        if i < cut then 2 else if i < q then 3 else 0 := by
      split_ifs <;> omega
    rw [combine] at e
    simp only [count_list]
    exact e
  have len : ts.length = 2 * cut + 3 * width := by
    have h := (color_coordinates n es hn hedge (fun _ => 1)).1
    simpa [ts, cut, width, List.map_const, List.sum_replicate, nsmul_eq_mul, Nat.mul_comm] using h
  have bound (c : ℕ × ℕ × ℕ → ℕ) (t) (ht : t ∈ ts)
      (hc : (ts.filter (fun x => decide (c x = c t))).length =
        if c t < cut then 2 else if c t < q then 3 else 0) : c t < q := by
    have hm : t ∈ ts.filter (fun x => decide (c x = c t)) :=
      List.mem_filter.mpr ⟨ht, by simp⟩
    have hp := List.length_pos_iff.mpr (List.ne_nil_of_mem hm)
    split_ifs at hc <;> omega
  change ts.length = 3 * q - cut ∧ _
  refine ⟨by omega, fun t ht => ?_, ?_, ?_, ?_⟩
  · exact ⟨bound Prod.fst t ht (hist t.1).1,
      bound (·.2.1) t ht (hist t.2.1).2.1, bound (·.2.2) t ht (hist t.2.2).2.2⟩
  · intro i hi
    have h := (hist i).1
    rw [ite_eq_left (show i < q from hi)] at h
    exact h
  · intro i hi
    have h := (hist i).2.1
    rw [ite_eq_left (show i < q from hi)] at h
    exact h
  · intro i hi
    have h := (hist i).2.2
    rw [ite_eq_left (show i < q from hi)] at h
    exact h

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.Karp
open MetaMathlibExt.ComplexityTheory

private lemma raw_mod {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun x => f x % g x) :=
  comp (pair hf hg) (natMod_raw : PolyRaw (fun p : ℕ × ℕ => p.1 % p.2))

private lemma raw_if_lt {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a b : α → ℕ} {f g : α → β}
    (ha : PolyRaw a) (hb : PolyRaw b) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => if a x < b x then f x else g x) :=
  (PolyRaw.ite (comp (pair ha hb) PolyRaw.natLt) hf hg).congr fun x => by simp

private lemma raw_if_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a b : α → ℕ} {f g : α → β}
    (ha : PolyRaw a) (hb : PolyRaw b) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => if a x = b x then f x else g x) :=
  (PolyRaw.ite (comp (pair ha hb) PolyRaw.natEq) hf hg).congr fun x => by simp

private lemma raw_nth {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List β} {k : α → ℕ} (hf : PolyRaw f) (hk : PolyRaw k) (d : β) :
    PolyRaw (fun x => (f x).getD (k x) d) := by
  have hd : PolyRaw (fun l : List β => l.headD d) := by
    let get (s : List Bool) := if s.isEmpty then bitEncode d else firstFrame s
    have hget : IsPolyTime get :=
      polyIte polyIsEmpty (polyConst _) polyFirstFrame
    refine ⟨get, hget, ?_⟩
    rintro (_ | ⟨b, bs⟩)
    · rfl
    · rw [PolyRaw.encode_cons]
      unfold get
      rw [firstFrame_delimit]
      change (if (delimit (bitEncode b) ++ bitEncode bs).isEmpty then bitEncode d
        else bitEncode b) = bitEncode b
      cases bitEncode b <;> rfl
  refine (comp (comp (pair hf hk) PolyRaw.dropTakeOne) hd).congr fun x => ?_
  rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getD_eq_getElem?_getD]
  simp [List.getElem?_drop]

private abbrev RawGraph := List Bool × List (List Bool × List Bool)
private abbrev Graph := List Bool × List (ℕ × ℕ)

private def graph (x : RawGraph) : Graph := (x.1, x.2.map fun e => (e.1.length, e.2.length))

private lemma raw_graph : PolyRaw graph :=
  pair fst (listMap snd (pair (comp (comp snd fst) length) (comp (comp snd snd) length)))

private def protect (s : List Bool) : List Bool := s.flatMap fun b => [true, b]

private lemma protect_append (s t : List Bool) : protect (s ++ t) = protect s ++ protect t :=
  List.flatMap_append

private lemma delimit_protect (s : List Bool) : delimit s = protect s ++ [false] := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    change true :: b :: delimit s = true :: b :: (protect s ++ [false])
    rw [ih]

private def scanGraphStep : Fin 3 → Bool → Fin 3 × List Bool
  | 0, true => (0, protect (delimit [true]))
  | 0, false => (1, [false])
  | 1, true => (1, protect (protect (delimit [true])))
  | 1, false => (2, protect [false])
  | _, true => (2, protect (delimit [true]))
  | _, false => (1, [false])

private def scanGraph : List Bool → List Bool := scan scanGraphStep (fun _ => []) 0

private lemma scanGraph_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    scanGraph (encodeE n es) =
      bitEncode ((List.replicate n true,
        es.map fun e => (List.replicate e.1 true, List.replicate e.2 true)) : RawGraph) := by
  have run₀ (k : ℕ) (r : List Bool) :
      scan scanGraphStep (fun _ => []) 0 (List.replicate k true ++ false :: r) =
        delimit (bitEncode (List.replicate k true)) ++ scan scanGraphStep (fun _ => []) 1 r := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, scan, scanGraphStep, ih,
        PolyRaw.encode_cons, delimit_protect, protect_append, List.append_assoc]
      rfl
  have run₁ (k : ℕ) (r : List Bool) :
      scan scanGraphStep (fun _ => []) 1 (List.replicate k true ++ false :: r) =
        protect (delimit (bitEncode (List.replicate k true))) ++
          scan scanGraphStep (fun _ => []) 2 r := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, scan, scanGraphStep, ih,
        PolyRaw.encode_cons, delimit_protect, protect_append, List.append_assoc]
      rfl
  have run₂ (k : ℕ) (r : List Bool) :
      scan scanGraphStep (fun _ => []) 2 (List.replicate k true ++ false :: r) =
        delimit (bitEncode (List.replicate k true)) ++ scan scanGraphStep (fun _ => []) 1 r := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, scan, scanGraphStep, ih,
        PolyRaw.encode_cons, delimit_protect, protect_append, List.append_assoc]
      rfl
  have es_eq : scan scanGraphStep (fun _ => []) 1 (edgeBits es) =
      bitEncode (es.map fun e => (List.replicate e.1 true, List.replicate e.2 true)) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      change scan scanGraphStep (fun _ => []) 1
        ((List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])) ++
          edgeBits es) = _
      simp only [List.cons_append, List.nil_append, List.append_assoc, run₁, run₂, ih,
        List.map_cons, PolyRaw.encode_cons, PolyRaw.encode_pair, delimit_protect, protect_append]
      rfl
  rw [scanGraph, encodeE_eq, run₀, es_eq]
  rfl

private def nVerts (x : Graph) := x.1.length
private def nEdges (x : Graph) := x.2.length
private def blockWidth (x : Graph) := (4 * nVerts x + 1) * nEdges x
private def lowerWidth (x : Graph) := 3 * nVerts x * nEdges x

private lemma vertices_bounded (x : Graph) : nVerts x ≤ (bitEncode x).length := by
  have h := PolyRaw.length_le_encode_list x.1
  simp only [PolyRaw.encode_prod, List.length_append, length_delimit]
  unfold nVerts
  omega

private lemma edges_bounded (x : Graph) : nEdges x ≤ (bitEncode x).length := by
  have h := PolyRaw.length_le_encode_list x.2
  simp only [PolyRaw.encode_prod, List.length_append]
  unfold nEdges
  omega

private noncomputable def widthBound : Polynomial ℕ := (4 * Polynomial.X + 1) * Polynomial.X

private lemma width_bounded (x : Graph) : blockWidth x ≤ widthBound.eval (bitEncode x).length := by
  simp only [blockWidth, widthBound, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
  gcongr <;> first | exact vertices_bounded x | exact edges_bounded x

private lemma raw_nVerts : PolyRaw nVerts := by
  unfold nVerts
  exact comp fst length

private lemma raw_nEdges : PolyRaw nEdges := by
  unfold nEdges
  exact comp snd length

private lemma raw_width : PolyRaw blockWidth :=
  natMul (natAdd (natMul (const 4) raw_nVerts) (const 1)) raw_nEdges

private lemma raw_lower : PolyRaw lowerWidth :=
  natMul (natMul (const 3) raw_nVerts) raw_nEdges

private lemma vertices_range : PolyRaw (fun x : Graph => List.range (nVerts x)) :=
  PolyRaw.range raw_nVerts Polynomial.X (by simpa using vertices_bounded)

private lemma edges_range : PolyRaw (fun x : Graph => List.range (nEdges x)) :=
  PolyRaw.range raw_nEdges Polynomial.X (by simpa using edges_bounded)

-- The inner map receives the graph, a vertex and an edge index.
private abbrev GridPoint := (Graph × ℕ) × ℕ

private lemma raw_ports (c : ℕ) :
    PolyRaw (fun x : Graph => portTriples (nVerts x) x.2 c) := by
  unfold portTriples
  apply listFlatMap vertices_range
  apply listMap (comp fst edges_range)
  have n : PolyRaw (fun z : GridPoint => nVerts z.1.1) := comp (comp fst fst) raw_nVerts
  have v : PolyRaw (fun z : GridPoint => z.1.2) := comp fst snd
  have e : PolyRaw (fun z : GridPoint => z.2) := snd
  have edge : PolyRaw (fun z : GridPoint => z.1.1.2.getD z.2 (0, 0)) :=
    raw_nth (comp (comp fst fst) snd) e (0, 0)
  have u₁ := comp edge fst
  have u₂ := comp edge snd
  have rank := natSub (natSub v (raw_if_lt u₁ v (const 1) (const 0)))
    (raw_if_lt u₂ v (const 1) (const 0))
  have base := natAdd (comp (comp fst fst) raw_lower) (natMul e (natAdd n (const 1)))
  have last := natAdd (natMul (const 3) (natAdd (natMul e n) v)) (const c)
  have dummy := natAdd (natAdd base (const 3)) rank
  have tail := pair (natAdd base (const c)) last
  exact raw_if_eq v u₁ (pair base tail) (raw_if_eq v u₂
    (pair (natAdd base (const 1)) tail) (pair dummy (pair dummy last)))

private lemma raw_3DM : PolyRaw (fun x : Graph => colorTriples (nVerts x) x.2) := by
  have free (c : ℕ) : PolyRaw (fun x : Graph => freeTriples (nVerts x) (nEdges x) c) := by
    unfold freeTriples
    apply listMap edges_range
    have n : PolyRaw (fun z : Graph × ℕ => nVerts z.1) := comp fst raw_nVerts
    have base := natAdd (comp fst raw_lower) (natMul snd (natAdd n (const 1)))
    exact pair (natAdd base (const 2)) (pair (natAdd base (const c)) (natAdd base n))
  have n : PolyRaw (fun z : GridPoint => nVerts z.1.1) := comp (comp fst fst) raw_nVerts
  have v : PolyRaw (fun z : GridPoint => z.1.2) := comp fst snd
  have e : PolyRaw (fun z : GridPoint => z.2) := snd
  have index (c : ℕ) := natAdd (natMul (const 3) (natAdd (natMul e n) v)) (const c)
  have pass (c : ℕ) : PolyRaw (fun x : Graph => passTriples (nVerts x) (nEdges x) c) := by
    unfold passTriples
    apply listFlatMap vertices_range
    apply listMap (comp fst edges_range)
    have base := natAdd (comp (comp fst fst) raw_lower) (natMul e (natAdd n (const 1)))
    exact pair (index c) (pair (index c) (natAdd base v))
  have absorb (c : ℕ) : PolyRaw (fun x : Graph => absorbTriples (nVerts x) (nEdges x) c) := by
    unfold absorbTriples
    apply listFlatMap vertices_range
    apply listMap (comp fst edges_range)
    have next := raw_mod (natAdd e (const 1)) (comp (comp fst fst) raw_nEdges)
    have shifted := natAdd (natMul (const 3) (natAdd (natMul next n) v)) (const c)
    exact pair (index c) (pair shifted (index c))
  exact PolyRaw.append (PolyRaw.append (PolyRaw.append
    (PolyRaw.append (PolyRaw.append (free 0) (free 1)) (free 2))
    (PolyRaw.append (PolyRaw.append (pass 0) (pass 1)) (pass 2)))
    (PolyRaw.append (PolyRaw.append (absorb 0) (absorb 1)) (absorb 2)))
    (PolyRaw.append (PolyRaw.append (raw_ports 0) (raw_ports 1)) (raw_ports 2))

private lemma raw_binVal {α : Type} [BitstringEncoding α] {q a b c d e : α → ℕ}
    (hq : PolyRaw q) (ha : PolyRaw a) (hb : PolyRaw b) (hc : PolyRaw c) (hd : PolyRaw d)
    (he : PolyRaw e) : PolyRaw (fun x => binVal (q x) (a x) (b x) (c x) (d x) (e x)) := by
  have r := natMul (const 4) hq
  have square := natMul r r
  have cube := natMul square r
  simp only [binVal, pow_succ, pow_zero, one_mul]
  exact natAdd (natAdd (natAdd (natAdd (natMul ha (natMul (const 9) cube))
    (natMul hb (natMul (const 9) square))) (natMul hc (natMul (const 9) r)))
    (natMul hd (const 9))) he

private lemma raw_binTarget : PolyRaw (fun x : Graph => binTarget (blockWidth x)) := by
  have last := natSub raw_width (const 1)
  exact raw_binVal raw_width (const 85) last last last (const 5)

private lemma raw_colorItems : PolyRaw (fun x : Graph => colorItems (nVerts x) x.2) := by
  have qRange := PolyRaw.range raw_width widthBound width_bounded
  have q : PolyRaw (fun z : Graph × ℕ => blockWidth z.1) := comp fst raw_width
  have digit := natSub (natSub q (const 1)) snd
  have group {r d : Graph × ℕ → ℕ} (hr : PolyRaw r) (hd : PolyRaw d) :
      PolyRaw (fun z : Graph × ℕ =>
        if z.2 < lowerWidth z.1 then [r z, d z] else [r z, d z, d z]) :=
    raw_if_lt snd (comp fst raw_lower) (PolyRaw.cons hr (PolyRaw.singleton hd))
      (PolyRaw.cons hr (PolyRaw.cons hd (PolyRaw.singleton hd)))
  have X : PolyRaw (fun x : Graph => xItems (blockWidth x) (lowerWidth x)) := by
    unfold xItems
    apply listFlatMap qRange
    have size (b : ℕ) := raw_binVal q (const 1) (const 0) (const 0) digit (const b)
    exact group (size 2) (size 1)
  have Y : PolyRaw (fun x : Graph => yItems (blockWidth x) (lowerWidth x)) := by
    unfold yItems
    apply listFlatMap qRange
    have size (b : ℕ) := raw_binVal q (const 4) (const 0) digit (const 0) (const b)
    exact group (size 2) (size 1)
  have Z : PolyRaw (fun x : Graph => zItems (blockWidth x) (lowerWidth x)) := by
    unfold zItems
    apply listFlatMap qRange
    have size (b : ℕ) := raw_binVal q (const 16) digit (const 0) (const 0) (const b)
    exact group (size 0) (size 2)
  have T : PolyRaw (fun x : Graph => tItems (blockWidth x) (colorTriples (nVerts x) x.2)) := by
    unfold tItems
    apply listMap raw_3DM
    exact raw_binVal (comp fst raw_width) (const 64) (comp (comp snd snd) snd)
      (comp (comp snd snd) fst) (comp snd fst) (const 1)
  exact PolyRaw.append (PolyRaw.append (PolyRaw.append X Y) Z) T

private def nBins (x : Graph) := (9 * nVerts x + 3) * nEdges x
private def capacity (x : Graph) := 5 * binTarget (blockWidth x) + 4

private noncomputable def capacityBound : Polynomial ℕ :=
  let Q := widthBound
  let R := 4 * Q
  let V := 85 * (9 * R ^ 3) + Q * (9 * R ^ 2) + Q * (9 * R) + Q * 9 + 5
  5 * V + 4

private def fromNumber {α : Type} [BitstringEncoding α] (q : Polynomial ℕ)
    (f : α → ℕ) (x : α) : List Bool :=
  List.replicate (min (f x) (q.eval (bitEncode x).length)) true

private lemma raw_fromNumber {α : Type} [BitstringEncoding α] {f : α → ℕ}
    (q : Polynomial ℕ) (hf : PolyRaw f) : PolyRaw (fromNumber q f) := by
  have cap : PolyRaw (fun x : α => q.eval (bitEncode x).length) := by
    simpa only [List.length_replicate] using comp (PolyRaw.replicateLength q) length
  have clipped : PolyRaw (fun x : α => min (f x) (q.eval (bitEncode x).length)) :=
    (raw_if_lt hf cap hf cap).congr (fun x => by split <;> omega)
  refine (listMap (f := fun _ _ => true)
    (PolyRaw.range clipped q fun _ => min_le_right _ _) (const true)).congr fun x => ?_
  rw [List.map_const', List.length_range, fromNumber]

private noncomputable def binsBound : Polynomial ℕ := (9 * Polynomial.X + 3) * Polynomial.X

-- Bound the unary representation of each padded item by the total load.
private noncomputable def itemBound : Polynomial ℕ := binsBound * capacityBound

private noncomputable def graphPacking (x : Graph) : UnaryPacking :=
  (fromNumber binsBound nBins x, fromNumber capacityBound capacity x,
    (paddedItems (binTarget (blockWidth x)) (colorItems (nVerts x) x.2)).map
      (fun w => fromNumber itemBound (Prod.snd : Graph × ℕ → ℕ) (x, w)))

private lemma raw_graphPacking : PolyRaw graphPacking := by
  have hp : PolyRaw nBins :=
    natMul (natAdd (natMul (const 9) raw_nVerts) (const 3)) raw_nEdges
  have hc : PolyRaw capacity := natAdd (natMul (const 5) raw_binTarget) (const 4)
  have hw : PolyRaw (fun x : Graph =>
      paddedItems (binTarget (blockWidth x)) (colorItems (nVerts x) x.2)) := by
    unfold paddedItems
    apply listMap raw_colorItems
    have target := comp (fst : PolyRaw (Prod.fst : Graph × ℕ → Graph)) raw_binTarget
    exact natAdd snd (natAdd target (const 1))
  unfold graphPacking
  refine pair (raw_fromNumber binsBound hp) (pair (raw_fromNumber capacityBound hc) ?_)
  apply listMap hw
  exact raw_fromNumber itemBound snd

private lemma graphPacking_eq (x : Graph)
    (total : (paddedItems (binTarget (blockWidth x)) (colorItems (nVerts x) x.2)).sum =
      nBins x * capacity x) :
    fromUnary (graphPacking x) =
      packingInstance (nBins x) (capacity x)
        (paddedItems (binTarget (blockWidth x)) (colorItems (nVerts x) x.2)) := by
  have pb : nBins x ≤ binsBound.eval (bitEncode x).length := by
    simp only [nBins, binsBound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
      Polynomial.eval_X]
    gcongr <;> first | exact vertices_bounded x | exact edges_bounded x
  have cb : capacity x ≤ capacityBound.eval (bitEncode x).length := by
    have h := width_bounded x
    have h' : blockWidth x - 1 ≤ widthBound.eval (bitEncode x).length :=
      (Nat.sub_le _ _).trans h
    simp only [capacityBound, capacity, binTarget, binVal, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_ofNat]
    gcongr
  simp only [fromUnary, graphPacking, fromNumber, List.length_replicate, min_eq_left pb,
    min_eq_left cb, List.map_map, Function.comp_def]
  congr 1
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro w hw
  apply min_eq_left
  have hl : (bitEncode x).length ≤ (bitEncode (x, w)).length := by
    rw [PolyRaw.encode_prod (x, w), List.length_append, length_delimit]
    change (bitEncode x).length ≤ 2 * (bitEncode x).length + 1 + (bitEncode w).length
    omega
  apply le_trans _ (MetaMathlibExt.TM2Composition.eval_mono itemBound hl)
  rw [itemBound, Polynomial.eval_mul]
  exact (List.le_sum_of_mem hw).trans (total.le.trans (Nat.mul_le_mul pb cb))

private lemma graphInstance_correct (x : Graph)
    (hn : 3 ≤ nVerts x) (hm : 0 < nEdges x)
    (hb : ∀ e ∈ x.2, e.1 < nVerts x ∧ e.2 < nVerts x ∧ e.1 ≠ e.2) :
    multiPurposeUnitJobShopWeightedTardinessDec (bitEncode (fromUnary (graphPacking x))) = true ↔
      (edgeGraph (nVerts x) x.2).Colorable 3 := by
  let q := blockWidth x
  let cut := lowerWidth x
  let ts := colorTriples (nVerts x) x.2
  let p := nBins x
  let B := binTarget q
  let ws := colorItems (nVerts x) x.2
  obtain ⟨hlen, ht, hx, hy, hz⟩ := color_data (nVerts x) x.2 hn hb
  have diff : 3 * q = p + cut := by
    dsimp [q, p, cut, blockWidth, lowerWidth, nBins, nEdges]
    ring
  have hcut : cut ≤ q := by
    have he : q = cut + (nVerts x + 1) * nEdges x := by
      dsimp [q, cut, blockWidth, lowerWidth]
      ring
    omega
  have hq : 1 ≤ q := Nat.mul_pos (by omega) hm
  have hp : 0 < p := Nat.mul_pos (by omega) hm
  have plen : ts.length = p := by
    change ts.length = 3 * q - cut at hlen
    omega
  have wlen : ws.length = 4 * p := by
    have h := (fourBinItems_length_and_pos q cut ts hq hcut hlen).1
    rw [plen] at h
    exact h
  have total : ws.sum = p * B := by
    have h := fourBinItems_sum q cut ts hq hcut hlen ht hx hy hz
    rw [plen] at h
    exact h
  have padtotal : (paddedItems B ws).sum = p * (5 * B + 4) := by
    unfold paddedItems
    rw [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [List.map_id', total, wlen]
    ring
  have padpos : ∀ a ∈ paddedItems B ws, 0 < a := by
    intro a ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    omega
  have horizon : 0 < p * (5 * B + 4) := Nat.mul_pos hp (by omega)
  rw [graphPacking_eq x padtotal]
  change multiPurposeUnitJobShopWeightedTardinessDec
      (bitEncode (packingInstance p (5 * B + 4) (paddedItems B ws))) = true ↔ _
  simp only [multiPurposeUnitJobShopWeightedTardinessDec, bitDecode_bitEncode, decide_eq_true_eq,
    packing_wellFormed _ _ _ horizon padpos, true_and]
  rw [packing_feasible_iff _ _ _ horizon padpos padtotal, padded_eq_exactFourBin p B ws wlen]
  have packing := threeDM_iff_exactFourBin q cut ts hq ht hx hy hz
  rw [plen] at packing
  exact packing.symm.trans (colorable_iff_threeDM (nVerts x) x.2 hn hm hb).symm

private lemma sat_graph_shape (x : List Bool) :
    ∃ n es, reduceCol x = encodeE n es ∧ 3 ≤ n ∧ 0 < es.length ∧
      ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
  unfold reduceCol
  split
  · rename_i φ _
    let s := colSt φ
    have h := colGood_colSt φ
    have exampleEdge : (0, 1) ∈ s.em.reverse := List.mem_reverse.mpr h.palette.1
    exact ⟨s.next, s.em.reverse, rfl, h.three_le,
      List.length_pos_iff.mpr (List.ne_nil_of_mem exampleEdge),
      fun e he => h.em_lt e (List.mem_reverse.mp he)⟩
  · refine ⟨4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], rfl,
      by decide, by decide, by decide⟩

/-- **SAT reduces to MULTIPURPOSE-MACHINE JOB SHOP `JMPM2|p_ij=1|Σw_iT_i`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Timkovsky (1998); Brucker and Knust, scheduling
classification, class `mpm_shop`. -/
public theorem satDec_polyManyOneRed_multiPurposeUnitJobShopWeightedTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiPurposeUnitJobShopWeightedTardinessDec
    := by
  obtain ⟨f, hf, hspec⟩ := comp (comp raw_graph raw_graphPacking) raw_unaryPacking
  have hs : IsPolyTime scanGraph := polyScan _ _ _
  refine ⟨f ∘ scanGraph ∘ reduceCol,
    (isPolyTime_reduceCol.comp hs).comp hf, fun x => ?_⟩
  obtain ⟨n, es, hr, hn, hm, hb⟩ := sat_graph_shape x
  let g : RawGraph := (List.replicate n true,
    es.map fun e => (List.replicate e.1 true, List.replicate e.2 true))
  have hg : graph g = (List.replicate n true, es) := by
    simp only [graph, g, List.map_map, Function.comp_def, List.length_replicate]
    simp
  have vn : nVerts (graph g) = n := by simp [hg, nVerts]
  have en : (graph g).2 = es := by rw [hg]
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hr, scanGraph_eq,
    hspec, Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
  change _ ↔ multiPurposeUnitJobShopWeightedTardinessDec
    (bitEncode (fromUnary (graphPacking (graph g)))) = true
  rw [graphInstance_correct (graph g) (vn.symm ▸ hn) (by simpa [nEdges, en] using hm)
    (by simpa [vn, en] using hb), vn, en]
  exact and_iff_right (fun e he => ⟨(hb e he).1, (hb e he).2.1⟩)

end MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardiness
