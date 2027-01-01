/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace WantedExt.Biology.RibosomeFlowDropOffWanted

open Set
open scoped Matrix

/-- **Ribosome flow model of extended objects with drop-off** (RFMEOD, $q = r = 1$).
For $1 \le \ell \le n$, positive hopping rates $\lambda_0,\ldots,\lambda_n$ and nonnegative
drop-off rates $\alpha_1,\ldots,\alpha_n$, construct the predicate on reader densities $x$ and
protein output $R$ specified below. A reader marks the left end of a particle of length $\ell$.
Coordinate `i : Fin n` represents site $i+1$ for $x$ and `drop` ($\alpha$); `hop` ($\lambda$)
is indexed from zero.

At every $t \ge 0$, both $x$ and the coverage $y = Px$ must lie in $[0,1]^n$. The matrix $P$
has ones on the diagonal and the $\ell-1$ subdiagonals immediately below it and zeros elsewhere:
$y_i$ sums the readers at sites $\max(1,i-\ell+1)$ through $i$. Set $y_j=0$ for $j>n$.
The entry flux is $f_0=\lambda_0(1-y_\ell)$, the other fluxes are
$f_i=\lambda_i x_i(1-y_{i+\ell})$ (so $f_n=\lambda_n x_n$), and $g_i=\alpha_i x_i$.
The predicate holds exactly when the state constraints above hold and, at every such time,
$\dot x_i=f_{i-1}-f_i-g_i$ for each site and $R=(\lambda_n+\alpha_n)x_n$.
The derivative at zero is from the right; values at negative times are unrestricted.

Source: [A. Jain and A. K. Gupta, *Modeling transport of extended interacting objects with
drop-off phenomenon* (§§2–4.1, Eqs. (1)–(8), (10)–(11), (21)–(24))][jain2022transport]. -/
def_wanted ribosomeFlowWithDropOff {n : ℕ} (ℓ : ℕ) (hℓ : 0 < ℓ) (hℓn : ℓ ≤ n)
    (hop : Fin (n + 1) → Ioi (0 : ℝ)) (drop : Fin n → Ici (0 : ℝ)) :
    let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
      if j ≤ i ∧ i.val < j.val + ℓ then 1 else 0
    let entry : Fin n := ⟨ℓ - 1, lt_of_lt_of_le (Nat.sub_lt hℓ Nat.zero_lt_one) hℓn⟩
    let last : Fin n := ⟨n - 1, Nat.sub_lt (lt_of_lt_of_le hℓ hℓn) Nat.zero_lt_one⟩
    { isTrajectory : (ℝ → Fin n → ℝ) → (ℝ → ℝ) → Prop //
      ∀ x R, isTrajectory x R ↔ ∀ t ∈ Ici (0 : ℝ),
        let y := P *ᵥ x t
        let f : Fin (n + 1) → ℝ := Fin.cons ((hop 0).val * (1 - y entry))
          (fun i ↦ (hop i.succ).val * x t i *
            (1 - if h : i.val + ℓ < n then y ⟨i.val + ℓ, h⟩ else 0))
        let g := fun i ↦ (drop i).val * x t i
        x t ∈ Icc 0 1 ∧ y ∈ Icc 0 1 ∧
          HasDerivWithinAt x (fun i ↦ f i.castSucc - f i.succ - g i) (Ici 0) t ∧
          R t = ((hop (Fin.last n)).val + (drop last).val) * x t last }

end WantedExt.Biology.RibosomeFlowDropOffWanted
