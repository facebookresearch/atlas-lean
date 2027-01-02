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
# The value of the decider

`eval_mainT`: if the parameters meet `DeciderSpec`, the value of `mainT` is that of
`reingoldSearch` on the decoded instance (and `0` on inputs that do not decode).
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Program

open Cslib.Complexity.LogReg

open Tm MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap
open MetaMathlibExt.BitstringEncoding

/-- **Value of the decider.** If the parameters meet `DeciderSpec` on `x`, the value of
`mainT` on `x` is `reingoldSearch H hd (numLevels d 2 |x|) (walkLength d 2 |x|) i` (as `0` or
`1`) if `x` decodes to the instance `i`, and `0` otherwise. -/
theorem eval_mainT {d : ℕ} (hd : 2 ≤ d) (H : RotationMap (Fin (d ^ 4)) (Fin d))
    {wf srcLt tgtLt srcEq fd : Tm 0} {tg : Tm 1} {rot : Tm 3} {x : List Bool} {B : ℕ}
    (hs : DeciderSpec hd H wf srcLt tgtLt srcEq fd tg rot x B) (env : Fin 0 → ℕ) :
    eval (mainT d wf srcLt tgtLt srcEq fd tg rot) x env =
      (match bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x with
        | some i => reingoldSearch H hd (numLevels d 2 x.length) (walkLength d 2 x.length) i
        | none => false).toNat := by
  have henv : env = Fin.elim0 := by funext i; exact i.elim0
  subst henv
  rcases hdec : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x with _ | ⟨n, E, s, t⟩
  · have hw : wellFormed x = false := bitDecode_eq_none_iff.1 hdec
    simp [mainT, hs.wf_eq, hw]
  have hw : wellFormed x = true := wellFormed_iff.2 ⟨_, hdec⟩
  have hD := hs.decoded hdec
  have h1 := hD.srcLt_eq
  have h2 := hD.tgtLt_eq
  have h3 := hD.srcEq_eq
  have h4 := hD.fd_eq
  have h5 := hD.tg_eq
  have hd0 : 0 < d := by omega
  have hd4 : 0 < d ^ 4 := pow_pos hd0 4
  set ℓ := numLevels d 2 x.length with hℓ
  set M := walkLength d 2 x.length
  set G := reingoldFamily (dartGraph n E (lab0 hd) (lab1 hd)) H (labelEquiv d) ℓ
  obtain ⟨enc, hR⟩ := hD.exists_enc
  have hmk : ∀ c : Fin (2 * E.length), enc (ReingoldVertex.mk c ⟨0, hd4⟩ ℓ) = c.val * (d ^ 4) ^ ℓ :=
    hR.enc_mk
  have hbase : ∀ w, (ReingoldVertex.base ℓ w).val = enc w / (d ^ 4) ^ ℓ := hR.enc_base
  have hrot : ∀ w l, eval rot x ![ℓ, enc w, (finProdFinEquiv l).val] = enc (G.rot (w, l)).1 :=
    hR.rot_eq
  have hM : Nat.clog 2 (2 * x.length * (d ^ 4) ^ ℓ) + 1 = M := rfl
  -- The search part.
  have hsearch : ∀ c (hc : c < 2 * E.length),
      eval (searchT d tg rot) x ![ℓ, M, c] =
        ((labelLists (allLabels d) M).any fun ls =>
          let y := ReingoldVertex.base ℓ (G.walkEnd (ReingoldVertex.mk ⟨c, hc⟩ ⟨0, hd4⟩ ℓ) ls)
          dartValid n E y && dartValue E y == t).toNat := by
    intro c hc
    set w₀ := ReingoldVertex.mk (⟨c, hc⟩ : Fin (2 * E.length)) (⟨0, hd4⟩ : Fin (d ^ 4)) ℓ
      with hw₀
    have hcheck : ∀ u, eval (checkT d tg rot) x ![ℓ, M, c, u] =
        (dartValid n E (ReingoldVertex.base ℓ (G.walkEnd w₀ (digitLabels hd0 M u))).val &&
          dartValue E (ReingoldVertex.base ℓ (G.walkEnd w₀ (digitLabels hd0 M u))).val ==
            t).toNat := by
      intro u
      have hwalk : walkFold (fun V L => eval rot x ![ℓ, V, L]) (d * d) u (c * (d ^ 4) ^ ℓ)
          M = enc (G.walkEnd w₀ (digitLabels hd0 M u)) := by
        rw [← hmk ⟨c, hc⟩]
        exact walkFold_enc hd0 G enc _ (fun w l => hrot w l) u w₀ M
      have hy := (ReingoldVertex.base ℓ (G.walkEnd w₀ (digitLabels hd0 M u))).2
      simp only [checkT, eval_app]
      simp only [Matrix.cons_val_fin_one, eval_app, eval_divT, Fin.isValue, Matrix.cons_val_zero,
        eval_walkT, eval_v, Fin.zero_eta, Matrix.cons_val, Fin.reduceFinMk, Matrix.cons_val_one,
        Fin.mk_one, eval_powT, eval_const]
      rw [hwalk, ← hbase]
      refine (congrArg (fun f => eval tg x f) ?_).trans (h5 _ hy)
      funext j
      fin_cases j
      rfl
    rw [eval_searchT']
    have key := any_labelLists_iff hd0 M fun ls =>
      let y := ReingoldVertex.base ℓ (G.walkEnd w₀ ls)
      dartValid n E y && dartValue E y == t
    by_cases hex : ∃ u < (d * d) ^ M,
        eval (checkT d tg rot) x ![ℓ, M, c, u] ≠ 0
    · have hany : ((labelLists (allLabels d) M).any fun ls =>
          let y := ReingoldVertex.base ℓ (G.walkEnd w₀ ls)
          dartValid n E y && dartValue E y == t) = true := by
        obtain ⟨u, hu, h⟩ := hex
        refine key.2 ⟨u, hu, ?_⟩
        rw [hcheck] at h
        simpa using h
      rw [ite_eq_left hex, hany]
      rfl
    · have hany : ((labelLists (allLabels d) M).any fun ls =>
          let y := ReingoldVertex.base ℓ (G.walkEnd w₀ ls)
          dartValid n E y && dartValue E y == t) = false := by
        rw [← Bool.not_eq_true, key]
        rintro ⟨u, hu, h⟩
        refine hex ⟨u, hu, ?_⟩
        rw [hcheck]
        simpa using h
      rw [ite_eq_right hex, hany]
      rfl
  -- The first dart.
  have hfirst : eval (ite (closed fd) (app (searchT d tg rot)
      ![v 0, v 1, sub (closed fd) (const 1)]) (const 0) : Tm 2) x
        ![ℓ, M] =
      (match firstDart n E s with
        | none => false
        | some c =>
          if hc : c < 2 * E.length then
            (labelLists (allLabels d) M).any fun ls =>
              let y := ReingoldVertex.base ℓ (G.walkEnd
                (ReingoldVertex.mk (⟨c, hc⟩ : Fin (2 * E.length)) (⟨0, hd4⟩ : Fin (d ^ 4)) ℓ) ls)
              dartValid n E y && dartValue E y == t
          else false).toNat := by
    rcases hf : firstDart n E s with _ | c
    · simp [h4, hf]
    · have hc : c < 2 * E.length := by
        have := (findUp_eq_some_iff.1 (show findUp _ 0 (2 * E.length) = some c from hf)).2.1
        omega
      have hargs : (fun i : Fin 3 =>
          eval ((![v 0, v 1, sub (closed fd) (const 1)] : Fin 3 → Tm 2) i)
          x ![ℓ, M]) = ![ℓ, M, c] := by
        funext i; fin_cases i <;> simp [h4, hf]
      simp only [eval_ite, eval_closed, h4, hf, Nat.add_one_ne_zero, ite_false, eval_app, hargs,
        dite_eq_left hc]
      exact hsearch c hc
  simp only [mainT, eval_ite, hs.wf_eq, hw, Bool.toNat_true, Nat.one_ne_zero, ite_false, eval_app]
  have hargs : (fun i : Fin 2 =>
      eval ((![levelsT d, app (walkLenT d) ![levelsT d]] : Fin 2 → Tm 0) i)
      x Fin.elim0) = ![ℓ, M] := by
    funext i; fin_cases i <;> simp [← hM, hℓ, numLevels]
  rw [hargs]
  simp only [coreT, eval_app, eval_andT, eval_orT, Matrix.cons_val_zero, Matrix.cons_val_one,
    eval_closed, h1, h2, h3, hfirst]
  simp only [toNat_and, toNat_or, reingoldSearch, Bool.and_assoc]
  rfl

end Cslib.Complexity.USTCON.Program
