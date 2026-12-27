/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination

/-!
# Interior rows of the CLM5 Richards step

In the upward-positive flux convention the upper interface enters a layer balance with a
minus sign. Substituting the affine fluxes gives one coefficient for each neighbour and a
diagonal coefficient with contributions from both interfaces and storage.

* `Domains.EarthScience.richards_interior_balance_iff` gives the local equivalence.
* `Domains.EarthScience.clm5_richards_column` applies it between the two boundary layers.

The column takes the hydraulic data and effective root fractions as inputs. Its coefficients
must obey the prescribed interface law. These results concern a proposed step, not existence
or uniqueness of a solution.
-/

namespace Domains.EarthScience

/-- **Tridiagonal form of the interior Richards balance.** Fix an interior layer $i$. Write
$x_{i-1},x_i,x_{i+1}$ for the real increments of volumetric liquid content above, in and below
that layer. Its thickness $\Delta z_i$ in mm and step duration $\Delta t$ in seconds are
positive. The real sink rate $e_i$ is positive for removal. With real coefficients and upward
flux positive, the interface fluxes in mm/s are

$$
\widehat q_{i-1}=q_{i-1}+L_{i-1}x_{i-1}+U_{i-1}x_i,\qquad
\widehat q_i=q_i+L_i x_i+U_i x_{i+1}.
$$

The local balance

$$
\frac{\Delta z_i}{\Delta t}x_i=-\widehat q_{i-1}+\widehat q_i-e_i
$$

holds if and only if

$$
-L_{i-1}x_{i-1}+\left(L_i-U_{i-1}-\frac{\Delta z_i}{\Delta t}\right)x_i+U_i x_{i+1}
=q_{i-1}-q_i+e_i.
$$

The algebra does not use positivity or divide by any row coefficient. Real division by zero
gives zero in Lean. -/
public theorem richards_interior_balance_iff {Δz Δt : ℝ} (_hz : 0 < Δz) (_ht : 0 < Δt)
    (xPrev x xNext qPrev LPrev UPrev q L U e : ℝ) :
    let upper := qPrev + LPrev * xPrev + UPrev * x
    let lower := q + L * x + U * xNext
    Δz / Δt * x = -upper + lower - e ↔
      -LPrev * xPrev + (L - UPrev - Δz / Δt) * x + U * xNext = qPrev - q + e := by
  dsimp only
  constructor <;> intro h <;> linear_combination -h

/-- **Tridiagonal form of the interior Richards balance: CLM5 column.** Take $N\ge 2$ layers
numbered from 1 to $N$. Boundary depths $0=b_0<b_1<\cdots<b_N$ increase downwards in mm.
Layer $i$ has thickness $\Delta z_i=b_i-b_{i-1}$ and node depth $b_{i-1}<z_i<b_i$.

In each layer the porosity satisfies $0<\phi_i\le 1$, the initial ice fraction $\eta_i\ge 0$
and the initial liquid fraction $0\le\theta_i\le\phi_i-\eta_i$. Take soil exponent $B_i>0$
and saturation potential $\psi_{s,i}<0$ in mm. Require

$$
0.01\le\theta_i/\phi_i\le 1,\qquad
\psi_i=\psi_{s,i}(\theta_i/\phi_i)^{-B_i}\ge -10^8\ \mathrm{mm}.
$$

For $1\le j<N$, let $d_j=z_{j+1}-z_j$, and let a bar denote the arithmetic mean over layers
$j,j+1$. Use prescribed saturated conductivity $K_{s,j}>0$ in mm/s. With ice occupancy
$F_j=\bar\eta_j/\bar\phi_j$ and moisture ratio $R_j=\bar\theta_j/\bar\phi_j$, put

$$
K_j=10^{-6F_j}K_{s,j}R_j^{2B_j+3},\qquad G_j=(\psi_j-\psi_{j+1}+d_j)/d_j.
$$

Use the slopes $P_i=-B_i\psi_i/\theta_i$ and
$D_j=(2B_j+3)10^{-6F_j}K_{s,j}R_j^{2B_j+2}/(2\bar\phi_j)$, including at the admissible
endpoints. Require the interface coefficients to satisfy

$$
q_j=-K_jG_j,\qquad L_j=-(K_j/d_j)P_j-D_jG_j,\qquad U_j=(K_j/d_j)P_{j+1}-D_jG_j.
$$

These restrictions select the model inputs even though the row algebra works for arbitrary
coefficients. No composition or root-fraction laws are inferred.

The step lasts $\Delta t>0$ seconds. Net surface input $I$ is signed: positive $I$ points
into the column. It and transpiration $E\ge 0$ are in mm/s. If $E>0$, prescribed effective
root fractions give sinks $e_i=r_{e,i}E$; if $E=0$, set $e_i=0$ without using fractions.
For a proposed increment vector $x$, define upward fluxes by

$$
\widehat q_0=-I,\qquad \widehat q_N=0,\qquad
\widehat q_j=q_j+L_j x_j+U_j x_{j+1}\quad(1\le j<N).
$$

A discrete solution satisfies all layer balances

$$
\frac{\Delta z_i}{\Delta t}x_i=-\widehat q_{i-1}+\widehat q_i-e_i\quad(1\le i\le N).
$$

For each $2\le i\le N-1$ the balance is equivalent to the row

$$
-L_{i-1}x_{i-1}+\left(L_i-U_{i-1}-\frac{\Delta z_i}{\Delta t}\right)x_i+U_i x_{i+1}
=q_{i-1}-q_i+e_i.
$$

Thus $x$ is a discrete solution exactly when these interior rows and the balances at $1,N$
hold. For $N=2$ there is no interior index. Updating content to $\theta_i+x_i$ changes water
storage by $x_i\Delta z_i$ mm. Real division by zero gives zero in Lean. Here the duration,
node spacings, porosities, mean porosities, liquid fractions and bases of all real powers are
positive. Predecessors are taken at positive indices. -/
public theorem clm5_richards_column {N : ℕ} (hN : 2 ≤ N) (b : ℕ → ℝ) (hb₀ : b 0 = 0)
    (hb : ∀ i, 1 ≤ i → i ≤ N → b (i - 1) < b i)
    (z φ θ η B ψs Ks : ℕ → ℝ)
    (_hnode : ∀ i, 1 ≤ i → i ≤ N → b (i - 1) < z i ∧ z i < b i)
    (_hsoil : ∀ i, 1 ≤ i → i ≤ N →
      0 < φ i ∧ φ i ≤ 1 ∧ 0 ≤ η i ∧ 0 ≤ θ i ∧ θ i ≤ φ i - η i ∧ 0 < B i ∧ ψs i < 0 ∧
      1 / 100 ≤ θ i / φ i ∧ θ i / φ i ≤ 1 ∧
      -(10 ^ 8 : ℝ) ≤ ψs i * (θ i / φ i) ^ (-B i))
    (_hKs : ∀ j, 1 ≤ j → j < N → 0 < Ks j)
    (q L U : ℕ → ℝ)
    (_hlaw : ∀ j, 1 ≤ j → j < N →
      let ψ (i : ℕ) := ψs i * (θ i / φ i) ^ (-B i)
      let P (i : ℕ) := -B i * ψ i / θ i
      let avg (f : ℕ → ℝ) := (f j + f (j + 1)) / 2
      let d := z (j + 1) - z j
      let F := avg η / avg φ
      let R := avg θ / avg φ
      let ice := (10 : ℝ) ^ (-6 * F)
      let K := ice * Ks j * R ^ (2 * B j + 3)
      let G := (ψ j - ψ (j + 1) + d) / d
      let D := (2 * B j + 3) * ice * Ks j * R ^ (2 * B j + 2) / (2 * avg φ)
      q j = -K * G ∧ L j = -(K / d) * P j - D * G ∧ U j = K / d * P (j + 1) - D * G)
    {Δt : ℝ} (ht : 0 < Δt) (I E : ℝ) (hE : 0 ≤ E) (r : 0 < E → ℕ → ℝ) (x : ℕ → ℝ) :
    let Δz (i : ℕ) := b i - b (i - 1)
    let e (i : ℕ) := if h : E = 0 then 0 else r (lt_of_le_of_ne hE (Ne.symm h)) i * E
    let affine (j : ℕ) := q j + L j * x j + U j * x (j + 1)
    let flux (j : ℕ) := if j = 0 then -I else if j < N then affine j else 0
    let balance (i : ℕ) := Δz i / Δt * x i = -flux (i - 1) + flux i - e i
    let row (i : ℕ) := -L (i - 1) * x (i - 1) + (L i - U (i - 1) - Δz i / Δt) * x i +
      U i * x (i + 1) = q (i - 1) - q i + e i
    let θnew (i : ℕ) := θ i + x i
    (∀ i, 2 ≤ i → i ≤ N - 1 → (balance i ↔ row i)) ∧
    ((∀ i, 1 ≤ i → i ≤ N → balance i) ↔
      b 1 / Δt * x 1 = I + affine 1 - e 1 ∧
      Δz N / Δt * x N = -affine (N - 1) - e N ∧
      ∀ i, 2 ≤ i → i ≤ N - 1 → row i) ∧
    (N = 2 → ¬∃ i : ℕ, 2 ≤ i ∧ i ≤ N - 1) ∧
    ∀ i, 1 ≤ i → i ≤ N → θnew i * Δz i - θ i * Δz i = x i * Δz i := by
  intro Δz e affine flux balance row θnew
  have internal (j : ℕ) (hj : 1 ≤ j) (hj' : j < N) : flux j = affine j := by
    simp [flux, hj', show j ≠ 0 by omega]
  have interior (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ N - 1) : balance i ↔ row i := by
    have hz : 0 < Δz i := by
      unfold Δz
      rw [lt_sub_iff_add_lt, zero_add]
      exact hb i (by omega) (by omega)
    unfold balance row
    rw [internal (i - 1) (by omega) (by omega), internal i (by omega) (by omega)]
    unfold affine
    rw [show i - 1 + 1 = i by omega]
    apply richards_interior_balance_iff hz ht
  have top : balance 1 ↔ b 1 / Δt * x 1 = I + affine 1 - e 1 := by
    unfold balance
    rw [internal 1 le_rfl hN]
    simp [flux, Δz, hb₀]
  have bottom : balance N ↔ Δz N / Δt * x N = -affine (N - 1) - e N := by
    unfold balance
    rw [internal (N - 1) (by omega) (by omega)]
    simp [flux, show N ≠ 0 by omega]
  refine ⟨interior, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h
    exact ⟨top.mp (h 1 le_rfl (by omega)), bottom.mp (h N (by omega) le_rfl),
      fun i hi hi' => (interior i hi hi').mp (h i (by omega) (by omega))⟩
  · rintro ⟨h₁, hN', hrow⟩ i hi hi'
    by_cases h : i = 1
    · exact h.symm ▸ top.mpr h₁
    by_cases h' : i = N
    · exact h'.symm ▸ bottom.mpr hN'
    exact (interior i (by omega) (by omega)).mpr (hrow i (by omega) (by omega))
  · rintro h ⟨i, hi, hi'⟩
    omega
  · intro i _ _
    unfold θnew
    rw [add_mul, add_sub_cancel_left]

end Domains.EarthScience
