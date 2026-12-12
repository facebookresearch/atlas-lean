/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PairedBitLikelihoodConnectivity
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] [DecidableEq I] (w : I → I → ℝ) (nn : ∀ i j,0≤w i j)
    (o : I) (p : I) (ne : o≠p) (noWin : ∀ j,w o j=0) :
    let L := fun (s : I → ℝ) => ∑ i,∑ j,w i j*Real.log (1+Real.exp (s j-s i))
    ¬∃! s : I → ℝ,s o=0 ∧ ∀ t,t o=0 → L s≤L t := by
  intro L h; have path := (paired_bit_likelihood_connectivity w nn o).2.1.mp h o p
  suffices all : ∀ j,Relation.ReflTransGen (fun i j => 0<w i j) o j → o=j from ne (all _ path)
  intro j reach; induction reach with
  | refl => rfl
  | tail _ win ih => rw [←ih,noWin] at win; exact False.elim (lt_irrefl _ win)
