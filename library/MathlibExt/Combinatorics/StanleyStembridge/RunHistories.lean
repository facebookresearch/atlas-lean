/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.ShapeWeights
public import MathlibExt.Combinatorics.StanleyStembridge.HistorySum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.List.OfFn

/-!
# From tableau growth to sums over column histories

The iterated linear operator and its expansion over column words give the same value for
every terminal observation. A white site at size `k` has index at most `k + 1`, so the finite
alphabet for a final size `n` omits no transition in the first `n` steps.
-/

namespace StanleyStembridge.GrowthTableau

private theorem column_bound {k : ℕ} (T : GrowthTableau k) {c : ℕ} (hc : c ∈ T.word) : c ≤ k := by
  have hmono : Antitone (fun j => T.word.count (j + 1)) := antitone_nat_of_succ_le fun j => by
    simpa only [List.take_length] using T.ballot T.word.length j
  have hpos := List.count_pos_iff.mpr hc
  have sub : Finset.Icc 1 c ⊆ T.word.toFinset := by
    intro i hi
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hi
    have hh := hmono (show i - 1 ≤ c - 1 by omega)
    simp only at hh
    rw [show i - 1 + 1 = i by omega, show c - 1 + 1 = c by omega] at hh
    exact List.mem_toFinset.mpr (List.count_pos_iff.mp (hpos.trans_le hh))
  have hh := (Finset.card_le_card sub).trans T.word.toFinset_card_le
  simpa [Nat.card_Icc, T.length_eq] using hh

private theorem white_bound {k r c : ℕ} (T : GrowthTableau k) (hc : c ∈ Maya.white (T.active r)) :
    0 < c ∧ c ≤ k + 1 := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hc).1
  refine ⟨Nat.succ_pos _, ?_⟩
  obtain he | hi := Finset.mem_insert.mp hj
  · omega
  · exact Nat.succ_le_succ (column_bound T (List.mem_of_mem_drop (List.mem_toFinset.mp hi)))

private noncomputable def obs {k : ℕ} (O : List ℕ → ℚ) : (GrowthTableau k →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun T => O T.word

private noncomputable def next (N r : ℕ) (O : List ℕ → ℚ) (w : List ℕ) : ℚ :=
  ∑ c : Fin N, Maya.weight (insert 0 (w.drop r).toFinset) (c.val + 1) * O (w ++ [c.val + 1])

private theorem one_step {k N : ℕ} (hk : k < N) (r : ℕ) (O : List ℕ → ℚ) (T : GrowthTableau k) :
    ∑ c : Maya.white (T.active r), Maya.weight (T.active r) c * O (T.word ++ [c.val]) =
      next N r O T.word := by
  classical
  let S := Maya.white (T.active r)
  let D := Finset.univ.filter fun c : Fin N => c.val + 1 ∈ S
  have hD (c : Fin N) : c ∈ D ↔ c.val + 1 ∈ S := by simp [D]
  calc
    _ = ∑ c ∈ D, Maya.weight (T.active r) (c.val + 1) * O (T.word ++ [c.val + 1]) := by
      let f (c : S) : Fin N := ⟨c.val - 1, by have hh := white_bound T c.property; omega⟩
      have he (c : S) : (f c).val + 1 = c.val := by
        have hh := white_bound T c.property
        dsimp [f]
        omega
      apply Finset.sum_bij (fun c _ => f c)
      · intro c _; exact (hD _).mpr ((he c).symm ▸ c.property)
      · intro c _ d _ h
        exact Subtype.ext ((he c).symm.trans
          ((congrArg (fun z : Fin N => z.val + 1) h).trans (he d)))
      · intro c hc
        exact ⟨⟨c.val + 1,(hD c).mp hc⟩, Finset.mem_univ _, Fin.ext (Nat.add_sub_cancel ..)⟩
      · intro c _; rw [he]
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro c _ hc
      have hn := mt (hD c).mpr hc
      simp [Maya.weight, show c.val + 1 ∉ Maya.white (T.active r) from hn]

private theorem omega_obs {k N : ℕ} (hk : k < N) (r : ℕ) (O : List ℕ → ℚ)
    (x : GrowthTableau k →₀ ℚ) : obs O (omegaAt r x) = obs (next N r O) x := by
  have hsingle (T : GrowthTableau (k + 1)) (q : ℚ) : obs O (Finsupp.single T q) = q * O T.word :=
    Finsupp.linearCombination_single ℚ q T
  simp only [omegaAt, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, hsingle,
    grow, smul_eq_mul, one_step hk]
  rfl

private theorem segment_restrict {k : ℕ} (w : Fin (k + 1) → ℕ) (p q : ℕ) (hq : q ≤ k) :
    History.segment w p q = History.segment (fun i : Fin k => w i.castSucc) p q := by
  ext c
  simp only [History.mem_segment]
  apply or_congr_right
  constructor
  · rintro ⟨i,hp,hi,rfl⟩
    exact ⟨⟨i.val, hi.trans_le hq⟩,hp,hi,rfl⟩
  · rintro ⟨i,hp,hi,rfl⟩
    exact ⟨i.castSucc,hp,hi,rfl⟩

private theorem segment_list {k : ℕ} (w : Fin k → ℕ) (p : ℕ) :
    History.segment w p k = insert 0 ((List.ofFn w).drop p).toFinset := by
  ext c
  simp only [History.mem_segment, Finset.mem_insert, List.mem_toFinset, List.mem_iff_getElem]
  apply or_congr_right
  constructor
  · rintro ⟨i,hp,hi,rfl⟩
    refine ⟨i.val - p, by simp; omega, ?_⟩
    rw [List.getElem_drop, List.getElem_ofFn]
    exact congrArg w (Fin.ext (by dsimp; omega))
  · rintro ⟨j,hj,rfl⟩
    have hi : p + j < k := by simp at hj; omega
    exact ⟨⟨p+j,hi⟩, by dsimp; omega, hi, by rw [List.getElem_drop, List.getElem_ofFn]⟩

private def mass {k : ℕ} (d : ℕ → ℕ) (w : Fin k → ℕ) : ℚ :=
  ∏ j : Fin k, Maya.weight (History.segment w (d j.val) j) (w j)

private theorem mass_extend {k : ℕ} (d : ℕ → ℕ) (w : Fin (k + 1) → ℕ) :
    mass d w = mass d (fun i : Fin k => w i.castSucc) * Maya.weight
      (insert 0 ((List.ofFn fun i : Fin k => w i.castSucc).drop (d k)).toFinset)
      (w (Fin.last k)) := by
  rw [mass, Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    exact congrArg (fun S => Maya.weight S (w i.castSucc)) (segment_restrict w (d i) i i.isLt.le)
  · exact congrArg (fun S => Maya.weight S (w (Fin.last k)))
      ((segment_restrict w (d k) k le_rfl).trans (segment_list _ _))

private theorem run_sum (d : ℕ → ℕ) (N k : ℕ) (hk : k ≤ N) (O : List ℕ → ℚ) :
    obs O (run d k) = ∑ w : Fin k → Fin N, mass d (fun j => (w j).val + 1) *
      O (List.ofFn fun j => (w j).val + 1) := by
  induction k generalizing O with
  | zero => simp [obs, run, mass, empty]
  | succ k ih =>
    rw [run, omega_obs (N := N) (by omega), ih (by omega)]
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (k + 1) => Fin N))
      (fun w => mass d (fun j => (w j).val + 1) * O (List.ofFn fun j => (w j).val + 1)),
      Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    rw [next, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    let f (j : Fin (k + 1)) := (Fin.snoc (α := fun _ => Fin N) w c j).val + 1
    change _ = mass d f * O (List.ofFn f)
    rw [mass_extend, List.ofFn_succ_last (f := f)]
    simp [f, mul_assoc]

/-- Evaluating a terminal word observation after all growth operators is exactly its finite
history sum. In particular an observation depending only on row shape may be evaluated using
the modular laws for paired histories. -/
public theorem observe_run {n : ℕ} (e : Hessenberg n) (O : List ℕ → ℚ) :
    (run (fun i => if h : i < n then e.cut ⟨i,h⟩ else 0) n).sum (fun T z => z * O T.word) =
      History.observe e (fun w => O (List.ofFn (History.columns w))) := by
  have h := run_sum (fun i => if h : i < n then e.cut ⟨i,h⟩ else 0) n n le_rfl O
  unfold History.observe History.weight History.columns
  simpa only [obs, Finsupp.linearCombination_apply, smul_eq_mul, mass, Fin.isLt, ↓reduceDIte,
    Fin.eta] using h

end StanleyStembridge.GrowthTableau
