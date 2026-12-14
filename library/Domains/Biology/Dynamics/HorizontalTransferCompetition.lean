/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.PlanarStability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Two-trait competition with horizontal transfer

Billiard, Collet, Ferrière, Méléard and Tran model bacteria that carry a trait inherited both
vertically and by horizontal transfer. For a resident trait $x$ and a mutant trait $y$, the large
population limit of the densities $n^x, n^y$ solves

  $\dot n^x = \bigl(r(x) - C(x,x) n^x - C(x,y) n^y + \frac{\alpha(x,y)}{\beta + \mu (n^x + n^y)}
  n^y\bigr) n^x$,
  $\dot n^y = \bigl(r(y) - C(y,x) n^x - C(y,y) n^y - \frac{\alpha(x,y)}{\beta + \mu (n^x + n^y)}
  n^x\bigr) n^y$,

with growth rates $r$, a competition kernel $C$, transfer rates $\tau$, the net transfer rate
$\alpha(x,y) = \tau(x,y) - \tau(y,x)$, and $(\beta, \mu) = (1, 0)$ for density-dependent,
$(0, 1)$ for frequency-dependent and $\beta, \mu > 0$ for Beddington–DeAngelis transfer. This
module proves three of the source's statements on this system: the Dulac identity, the boundary
equilibria with the matrices of partial derivatives of the field there, and the bounds on the number
of interior equilibria.

## Main definitions

* `field`: the vector field of the two-trait system.

## Main results

* `dulac_divergence`: for $u, v > 0$ the field divided by $uv$ has divergence
  $-(C(x,x) u + C(y,y) v)/(uv) < 0$.
* `boundary_equilibria`: the equilibria with a zero coordinate are $(0, 0)$,
  $(\bar n^x, 0)$ and $(0, \bar n^y)$, with $\bar n^x = r(x)/C(x,x)$; the matrices of partial
  derivatives of the field there are triangular, with eigenvalues $r(x), r(y)$ at the origin,
  $-r(x)$ and the invasion fitness $S(y;x)$ at $(\bar n^x, 0)$, and $S(x;y)$ and $-r(y)$ at
  $(0, \bar n^y)$.
* `interior_equilibria`: the equilibria with both coordinates positive are at most $3$ for
  Beddington–DeAngelis, at most $2$ for frequency-dependent and at most $1$ for density-dependent
  transfer, or they are infinitely many.

## Implementation notes

* A state is a vector $z = (n^x, n^y)$, `z : Fin 2 → ℝ`, and the traits are two elements of a type
  `𝒳`. The theorems assume the source's Assumptions (H) at the two traits, $r(x), r(y) > 0$ and
  $C > 0$ (the boundary statements need only $C(x,x), C(y,y) > 0$), and $\beta, \mu \ge 0$ with
  $\beta + \mu > 0$, which covers the source's three forms of transfer; the counts take any
  $\mu > 0$ when $\beta = 0$, and any $\beta > 0$ when $\mu = 0$.
* The matrices of partial derivatives are taken along the coordinate axes. At the origin with
  $\beta = 0$ and $\alpha(x,y) \ne 0$ the field has these partial derivatives but no derivative,
  as the transfer term $\alpha(x,y) n^x n^y / (\mu (n^x + n^y))$ is homogeneous of degree $1$,
  and its matrix of partial derivatives there is not a Jacobian.
* The source proves the counts by writing an interior equilibrium through $n = n^x + n^y$ and
  $p = n^x / n \in (0, 1)$: then $n = L(p)/Q(p)$ for a linear $L$ and a quadratic $Q$, and $p$ is
  a root of a polynomial of degree at most $3$, $2$ or $1$. That polynomial can vanish
  identically, and then every $p \in (0, 1)$ gives an interior equilibrium: for $r(x) = r(y)$,
  a constant kernel $C$ and $\tau(x,y) = \tau(y,x)$, every point of the open segment
  $n^x + n^y = r(x)/C(x,x)$ is one, whatever the form of transfer. For each form the source
  allows a line of fixed points instead of the bound; for frequency-dependent transfer the
  infinite set of interior equilibria need not lie on a line, and `interior_equilibria` states
  the alternative of infinitely many equilibria.
* Not stated here: the absence of cycles in the open quadrant, which the source deduces from the
  Dulac identity by the Bendixson–Dulac theorem; the instability of the origin, and the stability
  of the boundary equilibria along the axes and, by the sign of $S$, across them (Proposition 4.3,
  whose proof the source leaves to the reader); the possible phase portraits (Proposition 4.5);
  the convergence of the stochastic process to the system (Proposition 4.1); the invasion
  probability; and the trait substitution sequence (Theorem 5.1).

## References

* S. Billiard, P. Collet, R. Ferrière, S. Méléard and V. C. Tran, "Stochastic dynamics for
  adaptation and evolution of microorganisms", European Congress of Mathematics (2018), 525–550,
  https://doi.org/10.4171/176-1/25 (not read); the numbers quoted here are those of the preprint
  arXiv:1610.00983v2: Section 3.1 (Assumptions (H) and Remark 3.1), Section 4.1 (the system (4.1)
  and the invasion fitness (4.4)) and Section 4.2 (Propositions 4.2, 4.3 and 4.4).
-/

@[expose] public section

open MathlibExt.Biology.Dynamics.PlanarStability

namespace Domains.Biology.Dynamics.HorizontalTransferCompetition

variable {𝒳 : Type*}

/-- **Two-trait competition with horizontal transfer.** Let $\mathcal X$ be a type of traits,
$x, y \in \mathcal X$, $r : \mathcal X \to \mathbb R$ the growth rates,
$C, \tau : \mathcal X \times \mathcal X \to \mathbb R$ the competition kernel and the transfer
rates, $\beta, \mu \in \mathbb R$, and $\alpha(x,y) = \tau(x,y) - \tau(y,x)$. At a state
$z = (n^x, n^y) \in \mathbb R^2$, the field at $z$ is the vector with components

$$\Bigl(r(x) - C(x,x) n^x - C(x,y) n^y + \frac{\alpha(x,y)}{\beta + \mu (n^x + n^y)} n^y\Bigr)
  n^x$$

and

$$\Bigl(r(y) - C(y,x) n^x - C(y,y) n^y - \frac{\alpha(x,y)}{\beta + \mu (n^x + n^y)} n^x\Bigr)
  n^y,$$

where a quotient by $0$ is read as $0$.

Source: Introduced here, for the system (4.1) of S. Billiard, P. Collet, R. Ferrière, S. Méléard
and V. C. Tran, *Stochastic dynamics for adaptation and evolution of microorganisms*, European
Congress of Mathematics (2018) 525–550, Section 4.1 of arXiv:1610.00983v2, which is stated there
for two traits $x, y$ with $r(x), r(y) > 0$ and $C > 0$ (Assumptions (H) of Section 3.1), for
density-dependent ($\mu = 0$), frequency-dependent ($\beta = 0$) or Beddington–DeAngelis
($\beta, \mu \ne 0$) transfer (Remark 3.1), with $(\beta, \mu) = (1, 0)$ and $(0, 1)$ in the
first two cases in Proposition 4.4, and for densities $n^x, n^y \ge 0$, the limits of the numbers
of individuals of the two traits divided by the system size $K$ (Section 4.1). -/
noncomputable def field (r : 𝒳 → ℝ) (C τ : 𝒳 → 𝒳 → ℝ) (β μ : ℝ) (x y : 𝒳) (z : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  ![(r x - C x x * z 0 - C x y * z 1 + (τ x y - τ y x) / (β + μ * (z 0 + z 1)) * z 1) * z 0,
    (r y - C y x * z 0 - C y y * z 1 - (τ x y - τ y x) / (β + μ * (z 0 + z 1)) * z 0) * z 1]

section

variable {r : 𝒳 → ℝ} {C τ : 𝒳 → 𝒳 → ℝ} {β μ : ℝ} {x y : 𝒳}

/-- **The Dulac function 1/(uv) has negative divergence.** Let $\mathcal X$ be a set of traits,
$x, y \in \mathcal X$, $r : \mathcal X \to \mathbb R$ the growth rates,
$C, \tau : \mathcal X \times \mathcal X \to \mathbb R$ the competition kernel and the transfer
rates, $\beta, \mu \in \mathbb R$ and $\alpha(x,y) = \tau(x,y) - \tau(y,x)$. Let $P$ and $Q$ be
the components of the field of the two-trait competition system with horizontal transfer:
$P(n^x, n^y) = \bigl(r(x) - C(x,x) n^x - C(x,y) n^y + \alpha(x,y) n^y / (\beta + \mu (n^x + n^y))
\bigr) n^x$ and $Q(n^x, n^y) = \bigl(r(y) - C(y,x) n^x - C(y,y) n^y - \alpha(x,y) n^x /
(\beta + \mu (n^x + n^y))\bigr) n^y$, a quotient by $0$ being read as $0$. Assume
$C(x,x), C(y,y) > 0$, and let $u, v > 0$ with $\beta + \mu (u + v) \ne 0$. Then the derivative of
$s \mapsto P(s, v)/(s v)$ at $u$ plus the derivative of $t \mapsto Q(u, t)/(u t)$ at $v$ equals
$-(C(x,x) u + C(y,y) v)/(u v)$, and this value is negative.

Source: S. Billiard, P. Collet, R. Ferrière, S. Méléard and V. C. Tran, *Stochastic dynamics for
adaptation and evolution of microorganisms*, European Congress of Mathematics (2018) 525–550,
Proposition 4.2 of arXiv:1610.00983v2. -/
theorem dulac_divergence {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hD : β + μ * (u + v) ≠ 0)
    (hCx : 0 < C x x) (hCy : 0 < C y y) :
    deriv (fun s => field r C τ β μ x y ![s, v] 0 / (s * v)) u +
        deriv (fun t => field r C τ β μ x y ![u, t] 1 / (u * t)) v =
      -(C x x * u + C y y * v) / (u * v) ∧
    -(C x x * u + C y y * v) / (u * v) < 0 := by
  set α := τ x y - τ y x
  have h1 : ∀ s, s ≠ 0 → field r C τ β μ x y ![s, v] 0 / (s * v) =
      (r x - C x y * v) / v - C x x / v * s + α / (β + μ * (s + v)) := by
    intro s hs
    simp only [field, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  have h2 : ∀ t, t ≠ 0 → field r C τ β μ x y ![u, t] 1 / (u * t) =
      (r y - C y x * u) / u - C y y / u * t - α / (β + μ * (u + t)) := by
    intro t ht
    simp only [field, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  have hd1 : HasDerivAt (fun s => (r x - C x y * v) / v - C x x / v * s + α / (β + μ * (s + v)))
      (-(C x x / v) - α * μ / (β + μ * (u + v)) ^ 2) u := by
    have hlin : HasDerivAt (fun s => β + μ * (s + v)) μ u := by
      simpa using ((hasDerivAt_id u).add_const v).const_mul μ |>.const_add β
    have hinv := (hlin.inv hD).const_mul α
    have := ((hasDerivAt_id u).const_mul (C x x / v)).const_sub ((r x - C x y * v) / v)
    convert this.add hinv using 1
    · ext s; simp [div_eq_mul_inv]
    · ring
  have hd2 : HasDerivAt (fun t => (r y - C y x * u) / u - C y y / u * t - α / (β + μ * (u + t)))
      (-(C y y / u) + α * μ / (β + μ * (u + v)) ^ 2) v := by
    have hlin : HasDerivAt (fun t => β + μ * (u + t)) μ v := by
      simpa using ((hasDerivAt_id v).const_add u).const_mul μ |>.const_add β
    have hinv := (hlin.inv hD).const_mul α
    have := ((hasDerivAt_id v).const_mul (C y y / u)).const_sub ((r y - C y x * u) / u)
    convert this.sub hinv using 1
    · ext t; simp [div_eq_mul_inv]
    · ring
  have e1 : deriv (fun s => field r C τ β μ x y ![s, v] 0 / (s * v)) u =
      -(C x x / v) - α * μ / (β + μ * (u + v)) ^ 2 := by
    rw [← hd1.deriv]
    exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_ne.mem_nhds hu.ne')
      fun s hs => h1 s hs)
  have e2 : deriv (fun t => field r C τ β μ x y ![u, t] 1 / (u * t)) v =
      -(C y y / u) + α * μ / (β + μ * (u + v)) ^ 2 := by
    rw [← hd2.deriv]
    exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_ne.mem_nhds hv.ne')
      fun t ht => h2 t ht)
  refine ⟨?_, ?_⟩
  · rw [e1, e2]
    field_simp
    ring
  · have : 0 < C x x * u + C y y * v := by positivity
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)

private theorem update_zero (a b t : ℝ) : Function.update ![a, b] 0 t = ![t, b] := by
  funext i; fin_cases i <;> simp

private theorem update_one (a b t : ℝ) : Function.update ![a, b] 1 t = ![a, t] := by
  funext i; fin_cases i <;> simp

private theorem hasDerivAt_logistic (a b t₀ : ℝ) :
    HasDerivAt (fun t => (a - b * t) * t) (a - 2 * b * t₀) t₀ := by
  have := ((hasDerivAt_id t₀).const_mul b |>.const_sub a).mul (hasDerivAt_id t₀)
  convert this using 1
  · funext t; simp only [Pi.mul_apply, id]
  · simp only [id]; ring

/-- The derivative at $0$ of $t \mapsto (c - b t + \alpha t / (\beta + \mu (s + t))) k$. -/
private theorem hasDerivAt_transfer_gain (c b α β μ s k : ℝ) (hD : β + μ * s ≠ 0) :
    HasDerivAt (fun t => (c - b * t + α / (β + μ * (s + t)) * t) * k)
      ((-b + α / (β + μ * s)) * k) 0 := by
  have hlin : HasDerivAt (fun t => β + μ * (s + t)) μ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add s).const_mul μ |>.const_add β
  have hD' : β + μ * (s + 0) ≠ 0 := by simpa using hD
  have hq := ((hlin.inv hD').const_mul α).mul (hasDerivAt_id (0 : ℝ))
  have := (((hasDerivAt_id (0 : ℝ)).const_mul b).const_sub c |>.add hq).mul_const k
  convert this using 1
  · ext t; simp [div_eq_mul_inv]
  · simp only [id, Pi.inv_apply, add_zero, mul_zero, mul_one, zero_add]; ring

/-- The derivative at $0$ of $t \mapsto (c - b t - \alpha s / (\beta + \mu (s + t))) t$. -/
private theorem hasDerivAt_transfer_growth (c b α β μ s : ℝ) (hD : β + μ * s ≠ 0) :
    HasDerivAt (fun t => (c - b * t - α / (β + μ * (s + t)) * s) * t)
      (c - α / (β + μ * s) * s) 0 := by
  have hlin : HasDerivAt (fun t => β + μ * (s + t)) μ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add s).const_mul μ |>.const_add β
  have hD' : β + μ * (s + 0) ≠ 0 := by simpa using hD
  have hg := (((hasDerivAt_id (0 : ℝ)).const_mul b).const_sub c).sub
    (((hlin.inv hD').const_mul α).mul_const s)
  have := hg.mul (hasDerivAt_id (0 : ℝ))
  convert this using 1
  · ext t; simp [div_eq_mul_inv]
  · simp [div_eq_mul_inv]

private theorem denom_pos {β μ n : ℝ} (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hβμ : 0 < β + μ) (hn : 0 < n) :
    0 < β + μ * n := by
  rcases hβ.lt_or_eq with h | h
  · positivity
  · subst h
    have : 0 < μ := by linarith
    positivity

private theorem hasDerivAt_ratio_left (α β μ s : ℝ) (hD : β + μ * s ≠ 0) :
    HasDerivAt (fun t => α / (β + μ * (s + t)) * t) (α / (β + μ * s)) 0 := by
  have hlin : HasDerivAt (fun t => β + μ * (s + t)) μ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add s).const_mul μ |>.const_add β
  have hD' : β + μ * (s + 0) ≠ 0 := by simpa using hD
  have := ((hlin.inv hD').const_mul α).mul (hasDerivAt_id (0 : ℝ))
  convert this using 1
  · funext t; simp [div_eq_mul_inv]
  · simp [div_eq_mul_inv]

private theorem hasDerivAt_ratio_right (α β μ s : ℝ) (hD : β + μ * s ≠ 0) :
    HasDerivAt (fun t => α / (β + μ * (t + s)) * t) (α / (β + μ * s)) 0 := by
  convert hasDerivAt_ratio_left α β μ s hD using 1
  funext t; rw [add_comm t s]

private theorem hasDerivAt_mul_id_zero {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' 0) :
    HasDerivAt (fun t => g t * t) (g 0) 0 := by
  have := hg.mul (hasDerivAt_id (0 : ℝ))
  simp only [id, mul_zero, zero_add, mul_one] at this
  exact this

private theorem hasDerivAt_growth_right (c b a β μ s : ℝ) (hD : β + μ * s ≠ 0) :
    HasDerivAt (fun t => (c - b * t + a / (β + μ * (t + s)) * s) * t)
      (c + a / (β + μ * s) * s) 0 := by
  have hlin : HasDerivAt (fun t => β + μ * (t + s)) μ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).add_const s).const_mul μ |>.const_add β
  have hD' : β + μ * (0 + s) ≠ 0 := by simpa using hD
  have hg := (((hasDerivAt_id (0 : ℝ)).const_mul b).const_sub c).add
    (((hlin.inv hD').const_mul a).mul_const s)
  have := hasDerivAt_mul_id_zero hg
  convert this using 1
  · funext t; simp [div_eq_mul_inv]
  · simp [div_eq_mul_inv]

private theorem hasDerivAt_gain_right (c b a β μ s k : ℝ) (hD : β + μ * s ≠ 0) :
    HasDerivAt (fun t => (c - b * t + a / (β + μ * (t + s)) * t) * k)
      ((-b + a / (β + μ * s)) * k) 0 := by
  convert hasDerivAt_transfer_gain c b a β μ s k hD using 1
  funext t; rw [add_comm t s]

private theorem vec_eq_iff {z : Fin 2 → ℝ} {a b : ℝ} : z = ![a, b] ↔ z 0 = a ∧ z 1 = b := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [h0, h1]

private theorem vec_eq_zero_iff {z : Fin 2 → ℝ} : z = 0 ↔ z 0 = 0 ∧ z 1 = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [h0, h1]

/-- **Boundary equilibria and the partial derivatives of the field there.** Let $\mathcal X$ be a
set of traits, $x, y \in \mathcal X$, $r : \mathcal X \to \mathbb R$ the growth rates,
$C, \tau : \mathcal X \times \mathcal X \to \mathbb R$ the competition kernel and the transfer
rates, $\beta, \mu \in \mathbb R$ and $\alpha(a,b) = \tau(a,b) - \tau(b,a)$ for
$a, b \in \{x, y\}$. Let $P$ and $Q$ be the components of the field of the two-trait competition
system with horizontal transfer: $P(n^x, n^y) = \bigl(r(x) - C(x,x) n^x - C(x,y) n^y +
\alpha(x,y) n^y / (\beta + \mu (n^x + n^y))\bigr) n^x$ and $Q(n^x, n^y) = \bigl(r(y) -
C(y,x) n^x - C(y,y) n^y - \alpha(x,y) n^x / (\beta + \mu (n^x + n^y))\bigr) n^y$, a quotient by
$0$ being read as $0$. Assume $r(x), r(y), C(x,x), C(y,y) > 0$, $\beta, \mu \ge 0$ and
$\beta + \mu > 0$. Let
$\bar n^x = r(x)/C(x,x)$, $\bar n^y = r(y)/C(y,y)$, and let
$S(y;x) = r(y) - C(y,x) r(x)/C(x,x) + \alpha(y,x) r(x)/(\beta C(x,x) + \mu r(x))$ be the invasion
fitness, with $S(x;y)$ the same expression with $x$ and $y$ exchanged. Then:

* a state $z$ with a zero coordinate is an equilibrium exactly when $z$ is $(0, 0)$,
  $(\bar n^x, 0)$ or $(0, \bar n^y)$;
* at $(0, 0)$ the partial derivatives of the field form the matrix
  $J_0 = \begin{pmatrix} r(x) & 0 \\ 0 & r(y) \end{pmatrix}$;
* at $(\bar n^x, 0)$ they form
  $J_x = \begin{pmatrix} -r(x) & (\alpha(x,y)/(\beta + \mu \bar n^x) - C(x,y)) \bar n^x \\
  0 & S(y;x) \end{pmatrix}$;
* at $(0, \bar n^y)$ they form
  $J_y = \begin{pmatrix} S(x;y) & 0 \\
  -(C(y,x) + \alpha(x,y)/(\beta + \mu \bar n^y)) \bar n^y & -r(y) \end{pmatrix}$;
* the complex eigenvalues of $J_0$ are $r(x)$ and $r(y)$, those of $J_x$ are $-r(x)$ and
  $S(y;x)$, and those of $J_y$ are $S(x;y)$ and $-r(y)$.

The entry $(i, j)$ of each matrix is the derivative at the point of the component $i$ of the
field along the coordinate $j$.

Source: S. Billiard, P. Collet, R. Ferrière, S. Méléard and V. C. Tran, *Stochastic dynamics for
adaptation and evolution of microorganisms*, European Congress of Mathematics (2018) 525–550,
Proposition 4.3, for the equilibria with a zero coordinate, and (4.4), for the invasion fitness, of
arXiv:1610.00983v2; the source leaves the proof of Proposition 4.3 to the reader, and the matrices
of partial derivatives, their eigenvalues and the proofs are derived here. -/
theorem boundary_equilibria (hrx : 0 < r x) (hry : 0 < r y) (hCx : 0 < C x x) (hCy : 0 < C y y)
    (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hβμ : 0 < β + μ) :
    let J₀ : Matrix (Fin 2) (Fin 2) ℝ := !![r x, 0; 0, r y]
    let Jx : Matrix (Fin 2) (Fin 2) ℝ :=
      !![-r x, (-C x y + (τ x y - τ y x) / (β + μ * (r x / C x x))) * (r x / C x x);
        0, r y - C y x * r x / C x x + (τ y x - τ x y) * r x / (β * C x x + μ * r x)]
    let Jy : Matrix (Fin 2) (Fin 2) ℝ :=
      !![r x - C x y * r y / C y y + (τ x y - τ y x) * r y / (β * C y y + μ * r y), 0;
        (-C y x - (τ x y - τ y x) / (β + μ * (r y / C y y))) * (r y / C y y), -r y]
    (∀ z : Fin 2 → ℝ, (z 0 = 0 ∨ z 1 = 0) → (field r C τ β μ x y z = 0 ↔
      z = ![0, 0] ∨ z = ![r x / C x x, 0] ∨ z = ![0, r y / C y y])) ∧
    (∀ i j : Fin 2,
      HasDerivAt (fun t => field r C τ β μ x y (Function.update ![0, 0] j t) i) (J₀ i j) 0) ∧
    (∀ i j : Fin 2, HasDerivAt
      (fun t => field r C τ β μ x y (Function.update ![r x / C x x, 0] j t) i) (Jx i j)
      (![r x / C x x, 0] j)) ∧
    (∀ i j : Fin 2, HasDerivAt
      (fun t => field r C τ β μ x y (Function.update ![0, r y / C y y] j t) i) (Jy i j)
      (![0, r y / C y y] j)) ∧
    (∀ w : ℂ, w ∈ spectrum ℂ (J₀.map (algebraMap ℝ ℂ)) ↔ w = (r x : ℂ) ∨ w = (r y : ℂ)) ∧
    (∀ w : ℂ, w ∈ spectrum ℂ (Jx.map (algebraMap ℝ ℂ)) ↔
      w = ((-r x : ℝ) : ℂ) ∨ w = (Jx 1 1 : ℂ)) ∧
    (∀ w : ℂ, w ∈ spectrum ℂ (Jy.map (algebraMap ℝ ℂ)) ↔
      w = (Jy 0 0 : ℂ) ∨ w = ((-r y : ℝ) : ℂ)) := by
  intro J₀ Jx Jy
  set nx := r x / C x x with hnx
  set ny := r y / C y y with hny
  have hnx0 : 0 < nx := div_pos hrx hCx
  have hny0 : 0 < ny := div_pos hry hCy
  have hDx : β + μ * nx ≠ 0 := (denom_pos hβ hμ hβμ hnx0).ne'
  have hDy : β + μ * ny ≠ 0 := (denom_pos hβ hμ hβμ hny0).ne'
  have hCxnx : C x x * nx = r x := by rw [hnx]; field_simp
  have hCyny : C y y * ny = r y := by rw [hny]; field_simp
  set α := τ x y - τ y x with hα
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [vec_eq_zero_iff, vec_eq_iff, vec_eq_iff, vec_eq_iff]
    simp only [field, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases hz with h0 | h1
    · simp only [h0, mul_zero, sub_zero, zero_add, true_and, mul_eq_zero]
      constructor
      · rintro (h | h)
        · have : z 1 = r y / C y y := by
            field_simp
            linarith
          exact Or.inr (Or.inr this)
        · exact Or.inl h
      · rintro (h | ⟨h, -⟩ | h)
        · exact Or.inr h
        · exact absurd h (by rw [hnx]; exact hnx0.ne)
        · left
          rw [h, hny]
          field_simp
          ring
    · simp only [h1, mul_zero, sub_zero, add_zero, and_true, mul_eq_zero]
      constructor
      · rintro (h | h)
        · have : z 0 = r x / C x x := by
            field_simp
            linarith
          exact Or.inr (Or.inl this)
        · exact Or.inl h
      · rintro (h | h | ⟨-, h⟩)
        · exact Or.inr h
        · left
          rw [h, hnx]
          field_simp
          ring
        · exact absurd h (by rw [hny]; exact hny0.ne)
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [J₀, field, Fin.zero_eta, Fin.isValue, Function.update_self, ne_eq, one_ne_zero,
      zero_ne_one, not_false_eq_true, Function.update_of_ne, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, sub_zero, add_zero, zero_add, Matrix.cons_val_zero,
      Matrix.of_apply, Matrix.cons_val', Fin.mk_one]
    all_goals first
      | exact hasDerivAt_const _ _
      | simpa using hasDerivAt_logistic _ _ 0
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Jx, field, Fin.zero_eta, Fin.isValue, Function.update_self, ne_eq, one_ne_zero,
      zero_ne_one, not_false_eq_true, Function.update_of_ne, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, sub_zero, add_zero, Matrix.cons_val_zero,
      Matrix.of_apply, Matrix.cons_val', Fin.mk_one, Nat.succ_eq_add_one, Nat.reduceAdd]
    · convert hasDerivAt_logistic (r x) (C x x) nx using 1
      linarith
    · convert hasDerivAt_transfer_gain (r x - C x x * nx) (C x y) α β μ nx nx hDx using 1
    · exact hasDerivAt_const _ _
    · convert hasDerivAt_transfer_growth (r y - C y x * nx) (C y y) α β μ nx hDx using 1
      rw [hnx]
      have : β * C x x + μ * r x ≠ 0 := by
        have := denom_pos hβ hμ hβμ hnx0
        rw [hnx] at this
        intro h0
        have h2 : β * C x x + μ * r x = C x x * (β + μ * (r x / C x x)) := by
          field_simp
        rw [h2] at h0
        exact (mul_pos hCx this).ne' h0
      field_simp
      ring
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Jy, field, Fin.zero_eta, Fin.isValue, Function.update_self, ne_eq, one_ne_zero,
      zero_ne_one, not_false_eq_true, Function.update_of_ne, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, sub_zero, zero_add, Matrix.cons_val_zero,
      Matrix.of_apply, Matrix.cons_val', Fin.mk_one, Nat.succ_eq_add_one, Nat.reduceAdd]
    · convert hasDerivAt_growth_right (r x - C x y * ny) (C x x) α β μ ny hDy using 1
      · funext t; ring
      · rw [hny]
        have : β * C y y + μ * r y ≠ 0 := by
          have := denom_pos hβ hμ hβμ hny0
          rw [hny] at this
          intro h0
          have h2 : β * C y y + μ * r y = C y y * (β + μ * (r y / C y y)) := by
            field_simp
          rw [h2] at h0
          exact (mul_pos hCy this).ne' h0
        field_simp
        ring
    · exact hasDerivAt_const _ _
    · convert hasDerivAt_gain_right (r y - C y y * ny) (C y x) (-α) β μ ny ny hDy using 1
      · funext t; ring
      · ring
    · convert hasDerivAt_logistic (r y) (C y y) ny using 1
      linarith
  · intro w
    rw [mem_spectrum_iff_of_triangular (by simp [J₀])]
    simp [J₀]
  · intro w
    rw [mem_spectrum_iff_of_triangular (by simp [Jx])]
    simp [Jx]
  · intro w
    rw [mem_spectrum_iff_of_triangular (by simp [Jy])]
    simp [Jy]

end

/-! ### Interior equilibria -/

section Interior

open Polynomial

variable {r : 𝒳 → ℝ} {C τ : 𝒳 → 𝒳 → ℝ} {β μ : ℝ} {x y : 𝒳}

/-- $Q(p) = C(x,x) p^2 + (C(x,y) + C(y,x)) p (1 - p) + C(y,y) (1 - p)^2$. -/
private noncomputable def qf (C : 𝒳 → 𝒳 → ℝ) (x y : 𝒳) (p : ℝ) : ℝ :=
  C x x * p ^ 2 + (C x y + C y x) * p * (1 - p) + C y y * (1 - p) ^ 2

/-- $L(p) = r(x) p + r(y) (1 - p)$. -/
private noncomputable def lf (r : 𝒳 → ℝ) (x y : 𝒳) (p : ℝ) : ℝ := r x * p + r y * (1 - p)

/-- $K(p) = (r(x) C(y,x) - r(y) C(x,x)) p + (r(x) C(y,y) - r(y) C(x,y)) (1 - p)$. -/
private noncomputable def kf (r : 𝒳 → ℝ) (C : 𝒳 → 𝒳 → ℝ) (x y : 𝒳) (p : ℝ) : ℝ :=
  (r x * C y x - r y * C x x) * p + (r x * C y y - r y * C x y) * (1 - p)

private theorem qf_pos (hCxx : 0 < C x x) (hCxy : 0 < C x y) (hCyx : 0 < C y x)
    (hCyy : 0 < C y y) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < qf C x y p := by
  unfold qf
  have : 0 < 1 - p := by linarith
  positivity

private theorem lf_pos (hrx : 0 < r x) (hry : 0 < r y) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < lf r x y p := by
  unfold lf
  have : 0 < 1 - p := by linarith
  positivity

/-- An interior point is an equilibrium exactly when, with $n = u + v$ and $p = u / n$,
$n Q(p) = L(p)$ and $(\beta + \mu n) K(p) + \alpha L(p) = 0$. -/
private theorem field_eq_zero_iff {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hrx : 0 < r x) (hry : 0 < r y) (hD : β + μ * (u + v) ≠ 0) :
    field r C τ β μ x y ![u, v] = 0 ↔
      (u + v) * qf C x y (u / (u + v)) = lf r x y (u / (u + v)) ∧
      (β + μ * (u + v)) * kf r C x y (u / (u + v)) +
        (τ x y - τ y x) * lf r x y (u / (u + v)) = 0 := by
  have hn : u + v ≠ 0 := by positivity
  have hfield : field r C τ β μ x y ![u, v] = 0 ↔
      (r x - C x x * u - C x y * v) * (β + μ * (u + v)) + (τ x y - τ y x) * v = 0 ∧
        (r y - C y x * u - C y y * v) * (β + μ * (u + v)) - (τ x y - τ y x) * u = 0 := by
    rw [vec_eq_zero_iff]
    simp only [field, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_eq_zero, mul_eq_zero, or_iff_left hu.ne', or_iff_left hv.ne']
    constructor
    · rintro ⟨e1, e2⟩
      refine ⟨?_, ?_⟩
      · field_simp at e1
        linear_combination e1
      · field_simp at e2
        linear_combination e2
    · rintro ⟨e1, e2⟩
      refine ⟨?_, ?_⟩
      · field_simp
        linear_combination e1
      · field_simp
        linear_combination e2
  rw [hfield]
  have hQ : (u + v) * qf C x y (u / (u + v)) =
      (C x x * u ^ 2 + (C x y + C y x) * u * v + C y y * v ^ 2) / (u + v) := by
    unfold qf; field_simp; ring
  have hL : lf r x y (u / (u + v)) = (r x * u + r y * v) / (u + v) := by
    unfold lf; field_simp; ring
  have hK : kf r C x y (u / (u + v)) =
      ((r x * C y x - r y * C x x) * u + (r x * C y y - r y * C x y) * v) / (u + v) := by
    unfold kf; field_simp; ring
  rw [hQ, hL, hK, div_left_inj₀ hn]
  have hL1 : 0 < r x * u + r y * v := by positivity
  constructor
  · rintro ⟨e1, e2⟩
    have key1 : (β + μ * (u + v)) *
        (C x x * u ^ 2 + (C x y + C y x) * u * v + C y y * v ^ 2 - (r x * u + r y * v)) = 0 := by
      linear_combination (-u) * e1 - v * e2
    have q := (mul_eq_zero.mp key1).resolve_left hD
    refine ⟨by linarith, ?_⟩
    field_simp
    linear_combination (-(r x)) * e2 + r y * e1
  · rintro ⟨q, k⟩
    field_simp at k
    set A := (r x - C x x * u - C x y * v) * (β + μ * (u + v)) + (τ x y - τ y x) * v with hA
    set B := (r y - C y x * u - C y y * v) * (β + μ * (u + v)) - (τ x y - τ y x) * u with hB
    have h1 : u * A + v * B = 0 := by
      rw [hA, hB]; linear_combination (-(β + μ * (u + v))) * q
    have h2 : r x * B - r y * A = 0 := by
      rw [hA, hB]; linear_combination (-1 : ℝ) * k
    have hA0 : A * (r x * u + r y * v) = 0 := by linear_combination r x * h1 - v * h2
    have hB0 : B * (r x * u + r y * v) = 0 := by linear_combination r y * h1 + u * h2
    exact ⟨(mul_eq_zero.mp hA0).resolve_right hL1.ne', (mul_eq_zero.mp hB0).resolve_right hL1.ne'⟩

/-- The polynomial $Q$. -/
private noncomputable def qPoly (C : 𝒳 → 𝒳 → ℝ) (x y : 𝒳) : ℝ[X] :=
  Polynomial.C (C x x) * Polynomial.X ^ 2 +
    Polynomial.C (C x y + C y x) * Polynomial.X * (1 - Polynomial.X) +
    Polynomial.C (C y y) * (1 - Polynomial.X) ^ 2

/-- The polynomial $L$. -/
private noncomputable def lPoly (r : 𝒳 → ℝ) (x y : 𝒳) : ℝ[X] :=
  Polynomial.C (r x) * Polynomial.X + Polynomial.C (r y) * (1 - Polynomial.X)

/-- The polynomial $K$. -/
private noncomputable def kPoly (r : 𝒳 → ℝ) (C : 𝒳 → 𝒳 → ℝ) (x y : 𝒳) : ℝ[X] :=
  Polynomial.C (r x * C y x - r y * C x x) * Polynomial.X +
    Polynomial.C (r x * C y y - r y * C x y) * (1 - Polynomial.X)

private theorem eval_qPoly (p : ℝ) : (qPoly C x y).eval p = qf C x y p := by
  simp [qPoly, qf]

private theorem eval_lPoly (p : ℝ) : (lPoly r x y).eval p = lf r x y p := by
  simp [lPoly, lf]

private theorem eval_kPoly (p : ℝ) : (kPoly r C x y).eval p = kf r C x y p := by
  simp [kPoly, kf]

private theorem natDegree_qPoly : (qPoly C x y).natDegree ≤ 2 := by
  unfold qPoly; compute_degree

private theorem natDegree_lPoly : (lPoly r x y).natDegree ≤ 1 := by
  unfold lPoly; compute_degree

private theorem natDegree_kPoly : (kPoly r C x y).natDegree ≤ 1 := by
  unfold kPoly; compute_degree

/-- A set of points of $(0, 1)$ that are exactly the roots there of a polynomial of degree at most
$d$ has at most $d$ elements, or is infinite. -/
private theorem encard_le_or_infinite {S : Set ℝ} {G : ℝ[X]} {d : ℕ}
    (hS : S ⊆ Set.Ioo 0 1) (hdeg : G.natDegree ≤ d)
    (hiff : ∀ p ∈ Set.Ioo (0 : ℝ) 1, p ∈ S ↔ G.IsRoot p) : S.encard ≤ d ∨ S.Infinite := by
  by_cases hG : G = 0
  · right
    have : S = Set.Ioo 0 1 := by
      ext p
      exact ⟨fun h => hS h, fun h => (hiff p h).2 (by simp [hG])⟩
    rw [this]
    exact Set.Ioo_infinite (by norm_num)
  · left
    have hsub : S ⊆ (G.roots.toFinset : Set ℝ) := by
      intro p hp
      simpa [Polynomial.mem_roots hG] using (hiff p (hS hp)).1 hp
    calc S.encard ≤ (G.roots.toFinset : Set ℝ).encard := Set.encard_le_encard hsub
      _ = G.roots.toFinset.card := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ G.roots.card := by exact_mod_cast Multiset.toFinset_card_le _
      _ ≤ G.natDegree := by exact_mod_cast Polynomial.card_roots' G
      _ ≤ d := by exact_mod_cast hdeg

/-- The point $(n p, n (1 - p))$ with $n = L(p) / Q(p)$. -/
private noncomputable def pt (r : 𝒳 → ℝ) (C : 𝒳 → 𝒳 → ℝ) (x y : 𝒳) (p : ℝ) : Fin 2 → ℝ :=
  ![lf r x y p / qf C x y p * p, lf r x y p / qf C x y p * (1 - p)]

private theorem interior_eq_image (hrx : 0 < r x) (hry : 0 < r y) (hCxx : 0 < C x x)
    (hCxy : 0 < C x y) (hCyx : 0 < C y x) (hCyy : 0 < C y y) (hβ : 0 ≤ β) (hμ : 0 ≤ μ)
    (hβμ : 0 < β + μ) :
    {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1 ∧ field r C τ β μ x y z = 0} =
      pt r C x y '' {p ∈ Set.Ioo (0 : ℝ) 1 | (β + μ * (lf r x y p / qf C x y p)) *
        kf r C x y p + (τ x y - τ y x) * lf r x y p = 0} := by
  ext z
  constructor
  · rintro ⟨h0, h1, hz⟩
    have hz' : z = ![z 0, z 1] := vec_eq_iff.2 ⟨rfl, rfl⟩
    have hn : 0 < z 0 + z 1 := by positivity
    have hD := (denom_pos hβ hμ hβμ hn).ne'
    rw [hz', field_eq_zero_iff h0 h1 hrx hry hD] at hz
    obtain ⟨e1, e2⟩ := hz
    set p := z 0 / (z 0 + z 1) with hp
    have hp0 : 0 < p := div_pos h0 hn
    have hp1 : p < 1 := by rw [hp, div_lt_one hn]; linarith
    have hq := qf_pos hCxx hCxy hCyx hCyy hp0 hp1
    have hnl : lf r x y p / qf C x y p = z 0 + z 1 := by
      rw [div_eq_iff hq.ne']; linarith
    refine ⟨p, ⟨⟨hp0, hp1⟩, ?_⟩, ?_⟩
    · rw [hnl]; exact e2
    · conv_rhs => rw [hz']
      funext i
      fin_cases i
      · simp only [pt, hnl, Matrix.cons_val_zero, Fin.zero_eta]
        rw [hp]; field_simp
      · simp only [pt, hnl, Matrix.cons_val_one, Fin.mk_one]
        rw [hp]; field_simp; ring_nf
  · rintro ⟨p, ⟨⟨hp0, hp1⟩, hR⟩, rfl⟩
    have hq := qf_pos hCxx hCxy hCyx hCyy hp0 hp1
    have hl := lf_pos hrx hry hp0 hp1 (r := r) (x := x) (y := y)
    have hnpos : 0 < lf r x y p / qf C x y p := div_pos hl hq
    have h0 : 0 < pt r C x y p 0 := by
      simp only [pt, Matrix.cons_val_zero]; exact mul_pos hnpos hp0
    have h1 : 0 < pt r C x y p 1 := by
      simp only [pt, Matrix.cons_val_one]; exact mul_pos hnpos (by linarith)
    refine ⟨h0, h1, ?_⟩
    have hsum : pt r C x y p 0 + pt r C x y p 1 = lf r x y p / qf C x y p := by
      simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hratio : pt r C x y p 0 / (pt r C x y p 0 + pt r C x y p 1) = p := by
      rw [hsum]; simp only [pt, Matrix.cons_val_zero]; field_simp
    have hz' : pt r C x y p = ![pt r C x y p 0, pt r C x y p 1] := vec_eq_iff.2 ⟨rfl, rfl⟩
    have hD := (denom_pos hβ hμ hβμ (by rw [hsum]; exact hnpos) :
      0 < β + μ * (pt r C x y p 0 + pt r C x y p 1)).ne'
    rw [hz', field_eq_zero_iff h0 h1 hrx hry hD, hratio, hsum]
    exact ⟨by field_simp, hR⟩

private theorem injOn_pt (hrx : 0 < r x) (hry : 0 < r y) (hCxx : 0 < C x x)
    (hCxy : 0 < C x y) (hCyx : 0 < C y x) (hCyy : 0 < C y y) :
    Set.InjOn (pt r C x y) (Set.Ioo 0 1) := by
  intro p hp p' hp' h
  have key : ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      pt r C x y q 0 / (pt r C x y q 0 + pt r C x y q 1) = q := by
    rintro q ⟨hq0, hq1⟩
    have hqf := qf_pos hCxx hCxy hCyx hCyy hq0 hq1
    have hl := lf_pos hrx hry hq0 hq1 (r := r) (x := x) (y := y)
    simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  rw [← key p hp, ← key p' hp', h]

/-- **At most three interior equilibria, or infinitely many.** Let $\mathcal X$ be a set of
traits, $x, y \in \mathcal X$, $r : \mathcal X \to \mathbb R$ the growth rates,
$C, \tau : \mathcal X \times \mathcal X \to \mathbb R$ the competition kernel and the transfer
rates, $\beta, \mu \in \mathbb R$ and $\alpha(x,y) = \tau(x,y) - \tau(y,x)$. Let $P$ and $Q$ be
the components of the field of the two-trait competition system with horizontal transfer:
$P(n^x, n^y) = \bigl(r(x) - C(x,x) n^x - C(x,y) n^y + \alpha(x,y) n^y / (\beta + \mu (n^x + n^y))
\bigr) n^x$ and $Q(n^x, n^y) = \bigl(r(y) - C(y,x) n^x - C(y,y) n^y - \alpha(x,y) n^x /
(\beta + \mu (n^x + n^y))\bigr) n^y$, a quotient by $0$ being read as $0$. Assume
$r(x), r(y) > 0$, $C(a, b) > 0$ for $a, b \in \{x, y\}$, $\beta, \mu \ge 0$ and
$\beta + \mu > 0$, and let $E$ be the set of points $(n^x, n^y)$ with $n^x, n^y > 0$ at which
$P$ and $Q$ both vanish. Then:

* if $\beta > 0$ and $\mu > 0$ (Beddington–DeAngelis transfer), $E$ has at most $3$ elements or
  is infinite;
* if $\beta = 0$ (frequency-dependent transfer), $E$ has at most $2$ elements or is infinite;
* if $\mu = 0$ (density-dependent transfer), $E$ has at most $1$ element or is infinite.

Source: S. Billiard, P. Collet, R. Ferrière, S. Méléard and V. C. Tran, *Stochastic dynamics for
adaptation and evolution of microorganisms*, European Congress of Mathematics (2018) 525–550,
Proposition 4.4 of arXiv:1610.00983v2, there with the alternative of a line of fixed points for
each form of transfer. -/
theorem interior_equilibria (hrx : 0 < r x) (hry : 0 < r y) (hCxx : 0 < C x x)
    (hCxy : 0 < C x y) (hCyx : 0 < C y x) (hCyy : 0 < C y y) (hβ : 0 ≤ β) (hμ : 0 ≤ μ)
    (hβμ : 0 < β + μ) :
    let E := {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1 ∧ field r C τ β μ x y z = 0}
    (0 < β → 0 < μ → E.encard ≤ 3 ∨ E.Infinite) ∧
    (β = 0 → E.encard ≤ 2 ∨ E.Infinite) ∧
    (μ = 0 → E.encard ≤ 1 ∨ E.Infinite) := by
  intro E
  set α := τ x y - τ y x with hα
  set S := {p ∈ Set.Ioo (0 : ℝ) 1 | (β + μ * (lf r x y p / qf C x y p)) *
    kf r C x y p + α * lf r x y p = 0} with hSdef
  have hE : E = pt r C x y '' S :=
    interior_eq_image hrx hry hCxx hCxy hCyx hCyy hβ hμ hβμ
  have hinj : Set.InjOn (pt r C x y) S :=
    (injOn_pt hrx hry hCxx hCxy hCyx hCyy).mono fun p hp => hp.1
  have hS : S ⊆ Set.Ioo 0 1 := fun p hp => hp.1
  have transfer : ∀ d : ℕ, (S.encard ≤ d ∨ S.Infinite) → (E.encard ≤ d ∨ E.Infinite) := by
    intro d h
    rw [hE, hinj.encard_image, Set.infinite_image_iff hinj]
    exact h
  have mem_S : ∀ p ∈ Set.Ioo (0 : ℝ) 1, p ∈ S ↔ (β + μ * (lf r x y p / qf C x y p)) *
      kf r C x y p + α * lf r x y p = 0 := fun p hp => ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩
  refine ⟨fun hβ0 hμ0 => transfer 3 ?_, fun hβ0 => transfer 2 ?_, fun hμ0 => transfer 1 ?_⟩
  · refine encard_le_or_infinite (G := (Polynomial.C β * qPoly C x y +
      Polynomial.C μ * lPoly r x y) * kPoly r C x y +
      Polynomial.C α * lPoly r x y * qPoly C x y) hS ?_ ?_
    · unfold qPoly lPoly kPoly; compute_degree
    · intro p hp
      have hq := qf_pos hCxx hCxy hCyx hCyy hp.1 hp.2
      rw [mem_S p hp, Polynomial.IsRoot.def]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_qPoly,
        eval_lPoly, eval_kPoly]
      have : (β + μ * (lf r x y p / qf C x y p)) * kf r C x y p + α * lf r x y p =
          ((β * qf C x y p + μ * lf r x y p) * kf r C x y p +
            α * lf r x y p * qf C x y p) / qf C x y p := by
        field_simp
      rw [this, div_eq_zero_iff, or_iff_left hq.ne']
  · refine encard_le_or_infinite (G := Polynomial.C μ * kPoly r C x y +
      Polynomial.C α * qPoly C x y) hS ?_ ?_
    · unfold qPoly kPoly; compute_degree
    · intro p hp
      have hq := qf_pos hCxx hCxy hCyx hCyy hp.1 hp.2
      have hl := lf_pos hrx hry hp.1 hp.2 (r := r) (x := x) (y := y)
      rw [mem_S p hp, Polynomial.IsRoot.def]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_qPoly,
        eval_kPoly]
      have : (β + μ * (lf r x y p / qf C x y p)) * kf r C x y p + α * lf r x y p =
          lf r x y p / qf C x y p * (μ * kf r C x y p + α * qf C x y p) := by
        rw [hβ0]; field_simp; ring
      rw [this, mul_eq_zero, or_iff_right (div_pos hl hq).ne']
  · refine encard_le_or_infinite (G := Polynomial.C β * kPoly r C x y +
      Polynomial.C α * lPoly r x y) hS ?_ ?_
    · unfold lPoly kPoly; compute_degree
    · intro p hp
      rw [mem_S p hp, Polynomial.IsRoot.def]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_lPoly,
        eval_kPoly, hμ0, zero_mul, add_zero]

end Interior

end Domains.Biology.Dynamics.HorizontalTransferCompetition
