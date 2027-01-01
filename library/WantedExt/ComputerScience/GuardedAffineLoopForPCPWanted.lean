/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.PCP
public import Mathlib.Probability.Distributions.Uniform

@[expose] public section

set_option autoImplicit false

namespace WantedExt.ComputerScience.GuardedAffineLoopForPCPWanted

open Cslib.Decidability.Post (Domino)
open MetaMathlibExt.TM2Recursive (bitsVal)

/-- **Guarded affine loop for a Post correspondence instance.** Let
$P=((u_i,v_i))_{i=1}^{N}$ be a nonempty list of distinct dominoes over a finite alphabet.
Let $E$ encode words as bit strings, with $E(\varepsilon)=\varepsilon$ and
$E(ww')=E(w)E(w')$. Write $b(w)=|E(w)|$ and let $c(w)$ be the base-two value of $E(w)$,
most significant bit first, with $c(\varepsilon)=0$. The encoding is required to make
$c$ injective on all words, including the empty word.

The loop consists of an initial state and a one-step probability law on states
$(q,x,y,t)$, where $q\in\{q_0,q_1\}$ and $x,y,t\in\mathbb{R}$. Its initial state is
$(q_0,0,0,0)$. From $q_0$ the successor is $(q_1,0,0,0)$ with probability $1$.
From $q_1$, if $x=y$ and $x>0$, the successor is $(q_1,x,y,1)$ with probability $1$.
Otherwise the loop chooses $i$ with probability $1/N$ for each $1\le i\le N$ and moves to
$(q_1,\,2^{b(u_i)}x+c(u_i),\,2^{b(v_i)}y+c(v_i),\,t)$.

Source: Julian Müllner, Marcel Moosbrugger and Laura Kovács, *Strong Invariants Are Hard:
On the Hardness of Strongest Polynomial Invariants for (Probabilistic) Programs*,
arXiv:2307.10902v2 (2023), §§2.1 and 5.3, Figure 3. -/
def_wanted guardedAffineLoopForPCP {α : Type*} [_hfin : Finite α]
    (P : List (Domino α)) [_hN : Nonempty (Fin P.length)] (_hdistinct : P.Nodup)
    (E : List α → List Bool) (_hempty : E [] = [])
    (_happend : ∀ u v : List α, E (u ++ v) = E u ++ E v)
    (_hinj : Function.Injective (fun w : List α ↦ bitsVal (E w).reverse)) :
    let S := Bool × ℝ × ℝ × ℝ
    let b (w : List α) := (E w).length
    let c (w : List α) := bitsVal (E w).reverse
    { L : S × (S → PMF S) //
      L.1 = (false, 0, 0, 0) ∧
      ∀ (q : Bool) (x y t : ℝ),
        if q = false then
          L.2 (q, x, y, t) = PMF.pure (true, 0, 0, 0)
        else if x = y ∧ 0 < x then
          L.2 (q, x, y, t) = PMF.pure (true, x, y, 1)
        else
          ∀ s : S, L.2 (q, x, y, t) s =
            ∑ i : Fin P.length,
              if s = (true, (2 : ℝ) ^ (b (P.get i).1) * x + (c (P.get i).1 : ℝ),
                  (2 : ℝ) ^ (b (P.get i).2) * y + (c (P.get i).2 : ℝ), t)
              then ((P.length : ENNReal))⁻¹ else 0 }

end WantedExt.ComputerScience.GuardedAffineLoopForPCPWanted
