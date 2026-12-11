/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Program.Decider

import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# The register bound of the decider

`bounded_mainT`: if the parameters meet `DeciderSpec` with the bound `B` and
`sizeBound d |x| < B`, then every value the decider computes on `x` is below `B`.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Program

open Cslib.Complexity.LogReg

open Tm MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap
open MetaMathlibExt.BitstringEncoding

/-- **Register bound of the decider.** If the parameters meet `DeciderSpec` on `x` with the
bound `B` and `sizeBound d |x| < B`, then `mainT` is bounded by `B` on `x`. -/
theorem bounded_mainT {d : ℕ} (hd : 2 ≤ d) (H : RotationMap (Fin (d ^ 4)) (Fin d))
    {wf srcLt tgtLt srcEq fd : Tm 0} {tg : Tm 1} {rot : Tm 3} {x : List Bool} {B : ℕ}
    (hs : DeciderSpec hd H wf srcLt tgtLt srcEq fd tg rot x B)
    (hB : sizeBound d x.length < B) :
    Bounded B x (mainT d wf srcLt tgtLt srcEq fd tg rot) Fin.elim0 := by
  unfold sizeBound at hB
  have h0 : 0 < B := by omega
  have h1 : 1 < B := by omega
  have hd1 : 1 ≤ d := by omega
  have hd0 : 0 < d := by omega
  unfold mainT
  refine (bounded_ite _ _ _ _).2 ⟨hs.wf_bdd, ?_⟩
  rw [hs.wf_eq]
  rcases hw : wellFormed x
  · simp; omega
  simp only [Bool.toNat_true, Nat.one_ne_zero, ite_false]
  obtain ⟨⟨n, E, s, t⟩, hdec⟩ := wellFormed_iff.1 hw
  have hD := hs.decoded hdec
  set ℓ := numLevels d 2 x.length with hℓ
  set M := walkLength d 2 x.length with hMdef
  obtain ⟨enc, hR⟩ := hD.exists_enc
  have hmk : ∀ c : Fin (2 * E.length),
      enc (ReingoldVertex.mk c ⟨0, pow_pos hd0 4⟩ ℓ) = c.val * (d ^ 4) ^ ℓ := hR.enc_mk
  have hbase : ∀ w, (ReingoldVertex.base ℓ w).val = enc w / (d ^ 4) ^ ℓ := hR.enc_base
  have henc : ∀ w, enc w < 2 * E.length * (d ^ 4) ^ ℓ := hR.enc_lt
  have hMeq : Nat.clog 2 (2 * x.length * (d ^ 4) ^ ℓ) + 1 = M := rfl
  have hD1 : 1 ≤ d * d := Nat.mul_pos hd0 hd0
  have hDM : (d * d) ^ M ≤ (d * d) ^ (M + 1) := Nat.pow_le_pow_right hD1 (by omega)
  have hE : E.length ≤ x.length := by
    rw [← edgeCount_eq_of_bitDecode hdec]; exact edgeCount_le x
  have hargs : (fun i : Fin 2 => eval ((![levelsT d, app (walkLenT d) ![levelsT d]] :
      Fin 2 → Tm 0) i) x Fin.elim0) = ![ℓ, M] := by
    funext i; fin_cases i <;> simp [← hMeq, hℓ, numLevels]
  refine (bounded_app _ _ _ _).2 ⟨h0, fun j => ?_, ?_⟩
  · fin_cases j
    · exact bounded_levelsT hd1 (by omega)
    · refine (bounded_app _ _ _ _).2 ⟨h0, fun j => ?_, bounded_walkLenT _ ?_⟩
      · fin_cases j; exact bounded_levelsT hd1 (by omega)
      · simp only [Fin.isValue, Matrix.cons_val_zero, eval_levelsT]
        have : 4 * Nat.clog 2 (2 * d ^ 2 * (2 * x.length) ^ 2) = ℓ := rfl
        rw [this]
        omega
  rw [hargs]
  unfold coreT
  -- the search, at the first dart `c`
  have hsearch : ∀ c < 2 * E.length, Bounded B x (searchT d tg rot) ![ℓ, M, c] := by
    intro c hc
    set G := reingoldFamily (dartGraph n E (lab0 hd) (lab1 hd)) H (labelEquiv d) ℓ
    have hcK : c * (d ^ 4) ^ ℓ ≤ 2 * x.length * (d ^ 4) ^ ℓ :=
      Nat.mul_le_mul_right _ (by omega)
    refine bounded_searchT tg rot _ hd1 (by simp; omega) fun u hu => ?_
    have hu' : u < (d * d) ^ M := by simpa using hu
    have hwf : ∀ s', walkFold (fun V L => eval rot x ![ℓ, V, L]) (d * d) u (c * (d ^ 4) ^ ℓ) s' =
        enc (G.walkEnd (ReingoldVertex.mk ⟨c, hc⟩ ⟨0, pow_pos (by omega) 4⟩ ℓ)
          (digitLabels hd0 s' u)) := by
      intro s'
      rw [← hmk ⟨c, hc⟩]
      exact walkFold_enc hd0 G enc _ (fun w l => hR.rot_eq w l) u _ s'
    have hlt : ∀ w, enc w < B := fun w => by
      have h1 := henc w
      have h2 : 2 * E.length * (d ^ 4) ^ ℓ ≤ 2 * x.length * (d ^ 4) ^ ℓ :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    refine bounded_checkT tg rot _ hd1 ?_ (fun s' hs' => ?_) (fun s' _ => ?_) ?_
    · simp; omega
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at hs' ⊢
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_three]
      rw [hwf s']
      have hl : u / (d * d) ^ s' % (d * d) =
          (finProdFinEquiv (labOfNum hd0 (u / (d * d) ^ s' % (d * d)))).val :=
        (finProdFinEquiv_labOfNum hd0 (Nat.mod_lt _ (Nat.mul_pos hd0 hd0))).symm
      rw [hl]
      exact hR.rot_bdd _ _
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, Fin.isValue]
      rw [hwf s']
      exact hlt _
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, Fin.isValue]
      rw [hwf M, ← hbase]
      exact hD.tg_bdd _ (Fin.isLt _)
  have bS : Bounded B x (closed srcLt : Tm 2) ![ℓ, M] := by simpa using hD.srcLt_bdd
  have bT : Bounded B x (closed tgtLt : Tm 2) ![ℓ, M] := by simpa using hD.tgtLt_bdd
  have bE : Bounded B x (closed srcEq : Tm 2) ![ℓ, M] := by simpa using hD.srcEq_bdd
  have bI : Bounded B x (ite (closed fd) (app (searchT d tg rot)
      ![v 0, v 1, sub (closed fd) (const 1)]) (const 0) : Tm 2) ![ℓ, M] := by
    refine (bounded_ite _ _ _ _).2 ⟨by simpa using hD.fd_bdd, ?_⟩
    split
    · simp; omega
    · rename_i hfd
      rw [eval_closed] at hfd
      have hc : eval fd x Fin.elim0 - 1 < 2 * E.length := by
        rw [hD.fd_eq] at hfd ⊢
        rcases hf : firstDart n E s with _ | c
        · simp [hf] at hfd
        · have := (findUp_eq_some_iff.1
            (show findUp _ 0 (2 * E.length) = some c from hf)).2.1
          simp; omega
      refine (bounded_app _ _ _ _).2 ⟨h0, fun j => ?_, ?_⟩
      · fin_cases j
        · simp; omega
        · simp; omega
        · exact (bounded_sub _ _ _).2 ⟨by simpa using hD.fd_bdd, by simp; omega⟩
      · have e : (fun j => eval ((![v 0, v 1, sub (closed fd) (const 1)] :
            Fin 3 → Tm 2) j) x ![ℓ, M]) = ![ℓ, M, eval fd x Fin.elim0 - 1] := by
          funext j; fin_cases j <;> simp
        rw [e]
        exact hsearch _ hc
  have bO : Bounded B x (app orT ![closed srcEq, ite (closed fd) (app (searchT d tg rot)
      ![v 0, v 1, sub (closed fd) (const 1)]) (const 0)] : Tm 2) ![ℓ, M] :=
    (bounded_app _ _ _ _).2 ⟨h0, fun j => (by fin_cases j; exacts [bE, bI]),
      bounded_orT h1 (by simpa using eval_lt bE) (by simpa using eval_lt bI)⟩
  have bA : Bounded B x (app andT ![closed tgtLt, app orT ![closed srcEq,
      ite (closed fd) (app (searchT d tg rot) ![v 0, v 1, sub (closed fd) (const 1)])
        (const 0)]] : Tm 2) ![ℓ, M] :=
    (bounded_app _ _ _ _).2 ⟨h0, fun j => (by fin_cases j; exacts [bT, bO]),
      bounded_andT h1 (by simpa using eval_lt bT) (by simpa using eval_lt bO)⟩
  exact (bounded_app _ _ _ _).2 ⟨h0, fun j => (by fin_cases j; exacts [bS, bA]),
    bounded_andT h1 (by simpa using eval_lt bS) (by simpa using eval_lt bA)⟩

end Cslib.Complexity.USTCON.Program
