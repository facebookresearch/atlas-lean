/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Program.Search
public import CSLibExt.Computability.Complexity.USTCON.Program.Labels
public import CSLibExt.Computability.Complexity.USTCON.Input

import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The decider as a term

The term `mainT` decides undirected `s`-`t` connectivity on the encoded instance `x`, if its
parameters meet `DeciderSpec` on `x` for a `(d⁴, d, 1/16)`-graph `H` with `2 ≤ d`. It follows
`reingoldSearch` with `ℓ = numLevels d 2 |x|` levels and walks of length
`M = walkLength d 2 |x|` (the bound `|x|` on the number of edges): it checks that `x` is well
formed, compares `s` and `t` with `n` and with each other, finds the first dart `c` of value
`s`, and, for every number `u < (d²)^M`, walks in the `ℓ`-th graph of Reingold's family from the
vertex `(c, 0, …, 0)` along the label sequence of `u` (`digitLabels`) and tests whether the
base of the end is a valid dart of value `t`.

The pieces that read the instance (`wf`, `srcLt`, `tgtLt`, `srcEq`, `fd`, `tg`) and the rotation
map of Reingold's family (`rot`, on vertex numbers) are parameters; `eval_mainT` proves the value
of `mainT` from their specifications (`DeciderSpec`) (`DeciderEval.lean`), and `bounded_mainT`
its register bound (`DeciderBound.lean`).

## Main definitions

* `Cslib.Complexity.USTCON.Program.coreT`: the decision after the size parameters `ℓ`, `M`.
* `Cslib.Complexity.USTCON.Program.mainT`: the decider.
* `Cslib.Complexity.USTCON.Program.RotSpec`, `DecodedSpec`, `DeciderSpec`: what the parameters
  compute on one input.
* `Cslib.Complexity.USTCON.Program.sizeBound`: the bound on the other numbers the decider
  computes.

## Main results

* `Cslib.Complexity.USTCON.Program.walkFold_enc`: numeric walks follow the walks of a rotation
  map through a vertex numbering.

The walk and search terms `walkT`, `checkT`, `searchT` are in `Program.Search`.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Program

open Cslib.Complexity.LogReg

open Tm MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap
open MetaMathlibExt.BitstringEncoding

/-! ### The decider -/

/-- **The decision after the size parameters.** For the arguments `ℓ, M`: `s < n`, `t < n`, and
`s = t` or a successful search (`searchT`) from the first dart of `s` (the value of `fd` minus one,
if it is nonzero). -/
def coreT (d : ℕ) (srcLt tgtLt srcEq fd : Tm 0) (tg : Tm 1) (rot : Tm 3) : Tm 2 :=
  app andT ![closed srcLt, app andT ![closed tgtLt, app orT ![closed srcEq,
    ite (closed fd) (app (searchT d tg rot) ![v 0, v 1, sub (closed fd) (const 1)])
      (const 0)]]]

/-- **The decider.** `0` where `wf` is `0`; otherwise `coreT` with `ℓ = numLevels d 2 |x|` and
`M = walkLength d 2 |x|`. If the parameters meet `DeciderSpec` on `x`, then `wf` is `0` exactly on
malformed inputs; if they do so for a `(d⁴, d, 1/16)`-graph `H` with `2 ≤ d`, the value is nonzero
exactly when `x` decodes to an instance `i` with `ustconSpec i`. -/
def mainT (d : ℕ) (wf srcLt tgtLt srcEq fd : Tm 0) (tg : Tm 1) (rot : Tm 3) : Tm 0 :=
  ite wf (app (coreT d srcLt tgtLt srcEq fd tg rot) ![levelsT d, app (walkLenT d) ![levelsT d]])
    (const 0)

/-- **The rotation parameter on one input.** For the instance `(n, E, s, t)` decoded from `x`
and `ℓ = numLevels d 2 |x|`: the vertex numbering `enc` of the `ℓ`-th graph of Reingold's family
over the dart graph sends `(c, 0, …, 0)` to `c (d⁴)^ℓ`, has the base of each vertex as its
quotient by `(d⁴)^ℓ` and values below `2 |E| (d⁴)^ℓ`, and `rot`, with the arguments
`ℓ, enc w, finProdFinEquiv l`, computes `enc` of the rotation of `(w, l)` within the bound `B`. -/
structure RotSpec {d : ℕ} (hd : 2 ≤ d) (H : RotationMap (Fin (d ^ 4)) (Fin d)) (rot : Tm 3)
    (x : List Bool) (B n : ℕ) (E : List (ℕ × ℕ))
    (enc : ReingoldVertex (Fin (2 * E.length)) (Fin (d ^ 4)) (numLevels d 2 x.length) → ℕ) :
    Prop where
  enc_mk : ∀ c : Fin (2 * E.length), enc (ReingoldVertex.mk c ⟨0, pow_pos (by omega) 4⟩
    (numLevels d 2 x.length)) = c.val * (d ^ 4) ^ numLevels d 2 x.length
  enc_base : ∀ w, (ReingoldVertex.base (numLevels d 2 x.length) w).val =
    enc w / (d ^ 4) ^ numLevels d 2 x.length
  enc_lt : ∀ w, enc w < 2 * E.length * (d ^ 4) ^ numLevels d 2 x.length
  rot_eq : ∀ w l, eval rot x ![numLevels d 2 x.length, enc w, (finProdFinEquiv l).val] =
    enc ((reingoldFamily (dartGraph n E (lab0 hd) (lab1 hd)) H (labelEquiv d)
      (numLevels d 2 x.length)).rot (w, l)).1
  rot_bdd : ∀ w (l : Fin d × Fin d),
    Bounded B x rot ![numLevels d 2 x.length, enc w, (finProdFinEquiv l).val]

/-- **The instance parameters on a decodable input.** If `x` decodes to `(n, E, s, t)`: `srcLt`,
`tgtLt`, `srcEq` are the tests `s < n`, `t < n`, `s = t`, `fd` is `c + 1` for the first dart `c`
of value `s` (`0` if none), `tg` tests at a dart `y < 2|E|` that `y` is valid of value `t`, all
within the bound `B`, and `rot` meets `RotSpec` for some vertex numbering. -/
structure DecodedSpec {d : ℕ} (hd : 2 ≤ d) (H : RotationMap (Fin (d ^ 4)) (Fin d))
    (srcLt tgtLt srcEq fd : Tm 0) (tg : Tm 1) (rot : Tm 3) (x : List Bool) (B n : ℕ)
    (E : List (ℕ × ℕ)) (s t : ℕ) : Prop where
  srcLt_eq : eval srcLt x Fin.elim0 = (decide (s < n)).toNat
  tgtLt_eq : eval tgtLt x Fin.elim0 = (decide (t < n)).toNat
  srcEq_eq : eval srcEq x Fin.elim0 = (decide (s = t)).toNat
  fd_eq : eval fd x Fin.elim0 = (match firstDart n E s with | none => 0 | some c => c + 1)
  tg_eq : ∀ y < 2 * E.length, eval tg x ![y] = (dartValid n E y && dartValue E y == t).toNat
  srcLt_bdd : Bounded B x srcLt Fin.elim0
  tgtLt_bdd : Bounded B x tgtLt Fin.elim0
  srcEq_bdd : Bounded B x srcEq Fin.elim0
  fd_bdd : Bounded B x fd Fin.elim0
  tg_bdd : ∀ y < 2 * E.length, Bounded B x tg ![y]
  exists_enc : ∃ enc, RotSpec hd H rot x B n E enc

/-- **Specification of the parameters of the decider on one input.** On the input `x`: `wf`
computes `wellFormed x` within the bound `B`, and on decodable inputs the other parameters meet
`DecodedSpec`. -/
structure DeciderSpec {d : ℕ} (hd : 2 ≤ d) (H : RotationMap (Fin (d ^ 4)) (Fin d))
    (wf srcLt tgtLt srcEq fd : Tm 0) (tg : Tm 1) (rot : Tm 3) (x : List Bool) (B : ℕ) :
    Prop where
  wf_eq : eval wf x Fin.elim0 = (wellFormed x).toNat
  wf_bdd : Bounded B x wf Fin.elim0
  decoded : ∀ {n s t : ℕ} {E : List (ℕ × ℕ)},
    bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x = some (n, E, s, t) →
    DecodedSpec hd H srcLt tgtLt srcEq fd tg rot x B n E s t

/-- **Walks through vertex numbers.** If `R` computes the rotation of `G` on the vertex numbers
`enc` and the label numbers `num`, folding `R` over the label numbers of `ls` from `enc w` gives
`enc` of the end of the walk from `w` along `ls`. -/
private theorem foldl_enc {V L : Type*} (G : RotationMap V L) (enc : V → ℕ) (R : ℕ → ℕ → ℕ)
    (num : L → ℕ) (hR : ∀ w l, R (enc w) (num l) = enc (G.rot (w, l)).1) :
    ∀ (ls : List L) (w : V), (ls.map num).foldl R (enc w) = enc (G.walkEnd w ls)
  | [], _ => rfl
  | l :: ls, w => by
    rw [List.map_cons, List.foldl_cons, hR, foldl_enc G enc R num hR ls, walkEnd_cons]

/-- **Numeric walks through vertex numbers.** If `R` computes the rotation of `G` on the vertex
numbers `enc` and the label numbers `finProdFinEquiv l`, then `walkFold R (d * d) u (enc w) s` is
`enc` of the end of the walk from `w` along the label sequence `digitLabels hd0 s u`. -/
theorem walkFold_enc {d : ℕ} {V : Type*} (hd0 : 0 < d) (G : RotationMap V (Fin d × Fin d))
    (enc : V → ℕ) (R : ℕ → ℕ → ℕ)
    (hR : ∀ w l, R (enc w) (finProdFinEquiv l).val = enc (G.rot (w, l)).1)
    (u : ℕ) (w : V) (s : ℕ) :
    walkFold R (d * d) u (enc w) s = enc (G.walkEnd w (digitLabels hd0 s u)) := by
  have hdig : ((List.range s).map fun i => u / (d * d) ^ i % (d * d)) =
      (digitLabels hd0 s u).map (fun l => (finProdFinEquiv l).val) := by
    simp only [digitLabels, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply]
    rw [finProdFinEquiv_labOfNum hd0 (Nat.mod_lt _ (Nat.mul_pos hd0 hd0))]
  rw [walkFold, hdig, foldl_enc G enc R (fun l => (finProdFinEquiv l).val) hR]

/-- **The size bound of the decider.** A bound, for inputs of length `n`, on all numbers the
decider computes besides those of its parameters. -/
def sizeBound (d n : ℕ) : ℕ :=
  8 * (2 * d ^ 2 * (2 * n) ^ 2) + 8 * (2 * n * (d ^ 4) ^ numLevels d 2 n) +
    8 * (d ^ 4) ^ numLevels d 2 n + 8 * d ^ 4 + 8 * d ^ 2 +
    16 * (d * d) ^ (walkLength d 2 n + 1) + 8 * numLevels d 2 n + 8 * walkLength d 2 n +
    16 * n + 16

end Cslib.Complexity.USTCON.Program
