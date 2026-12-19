/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.PRF
public import CSLibExt.Crypto.Framework.Presampling
import Mathlib.Logic.Equiv.Set

/-!
# Uniform random function experiments

Restricting a uniformly random function with finite domain and finite nonempty range to distinct
coordinates gives a uniformly random function on those coordinates. In the two PRF experiments
with finite nonempty sets of keys, answers and distinguisher coins and a finite query set, one
can sample the distinguisher's coins before sampling the key or random function.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, January
  2023, Section 4.4.1 (Attack Game 4.2) and Section 4.4.4 (proof of Theorem 4.8).
* `CSLibExt/Crypto/SymmetricKey/PRGFromPRF.lean` formalizes the fixed-list restriction law in
  `uniformOfFintype_map_eval`; the theorem here allows an arbitrary finite index type.
-/

public section

namespace Cslib.Crypto.Framework

open Cslib.Probability.PMF

/-- **Restriction of a uniform random function.** Let $I$ and $J$ be finite sets with decidable
equality, let $A$ be a finite nonempty set, and let $e : I \hookrightarrow J$ be an injection.
If $f : J \to A$ is uniform, then $f \circ e : I \to A$ is uniform. The statement also holds
for empty $I$. -/
theorem uniformOfFintype_map_restrict {I J A : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype A] [Nonempty A] (e : I ↪ J) :
    (uniformOfFintype (J → A)).map (fun f => f ∘ e) = uniformOfFintype (I → A) := by
  classical
  let C := (Set.range e)ᶜ
  let split : I ⊕ C ≃ J :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl C)).trans
      (Equiv.Set.sumCompl (Set.range e))
  let tables : (J → A) ≃ (I → A) × (C → A) :=
    (Equiv.arrowCongr split.symm (Equiv.refl A)).trans (Equiv.sumArrowEquivProdArrow I C A)
  calc
    _ = (uniformOfFintype ((I → A) × (C → A))).map Prod.fst := by
      rw [← uniformOfFintype_map_equiv tables, PMF.map_comp]
      rfl
    _ = _ := by
      rw [show (Prod.fst : (I → A) × (C → A) → I → A) = (fun p => id p.1) from rfl,
        uniformOfFintype_map_fst, PMF.map_id]

end Cslib.Crypto.Framework

namespace Cslib.Crypto.PRF

open Cslib.Crypto.Framework Cslib.Probability.PMF

private theorem map_uniform_swap {T S : Type*} [Fintype T] [Nonempty T] [Fintype S]
    [Nonempty S] (g : T × S → Bool) :
    (uniformOfFintype (T × S)).map g =
      (uniformOfFintype S).bind fun s => (uniformOfFintype T).map fun t => g (t, s) := by
  rw [← uniformOfFintype_map_equiv (Equiv.prodComm S T), PMF.map_comp, uniformOfFintype_map_prod]
  rfl

/-- **PRF advantage with the distinguisher coins sampled first.** For a keyed function
$F : K \to X \to Y$ and a Boolean-output adaptive oracle experiment $D$ with coins in $S$, let
$K$, $X$, $Y$ and $S$ be finite with $K$, $Y$ and $S$ nonempty. Its PRF advantage equals the
advantage between the games that first sample uniform $s$ and then run $D(s)$ against $F_k$
for an independent uniform key $k$ or against an independent uniform function $X \to Y$,
respectively. -/
theorem prfAdvantage_eq_advantage_bind {K X Y S : Type*} [Fintype K] [Nonempty K] [Fintype X]
    [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype S] [Nonempty S] (F : K → X → Y)
    (D : S → OracleComp X Y Bool) :
    prfAdvantage F D = advantage
      ((uniformOfFintype S).bind fun s => (uniformOfFintype K).map fun k => (D s).run (F k))
      ((uniformOfFintype S).bind fun s => (uniformOfFintype (X → Y)).map fun f => (D s).run f) := by
  unfold prfAdvantage prfReal prfRand advantage winProb
  rw [map_uniform_swap (fun p : K × S => (D p.2).run (F p.1)),
    map_uniform_swap (fun p : (X → Y) × S => (D p.2).run p.1)]

end Cslib.Crypto.PRF
