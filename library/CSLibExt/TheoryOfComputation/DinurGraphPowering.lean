/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.PCP.DinurGraphPowering
public import MathlibExt.Combinatorics.RotationMap

import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dinur's amplification lemma for graph powering

This file proves `DinurGraphPowering.dinur_graph_powering`, Dinur's amplification lemma for
graph powering: for a degree `d`, an alphabet size `q` and a spectral bound `0 < λ < d` there is
`β₂ > 0` with `UNSAT(G^t) ≥ β₂ √t min(UNSAT(G), 1/t)` for every `t ≥ 1` and every `d`-regular
constraint graph `G` with a self-loop at each vertex and spectral bound `λ`.

The proof follows Dinur's argument and splits on the length `t` of the walks.

* Short walks. Read off each vertex's own value along its self-loops. Each constraint of `G`
  that this assignment violates gives a violated edge of `G^t`, whose walk takes that edge and
  then self-loops, so `UNSAT(G^t) ≥ UNSAT(G) / d^(t-1)`.
* Long walks. For each vertex `x`, maximize walk-weighted endpoint support: an endpoint `u`
  supports a value if its label assigns that value along some walk of `⌈t/2⌉` steps back to
  `x`. Weight `u` by the number of walks of that length from `x` to `u`, not by the number of
  witnesses. A middle edge violated by this assignment can witness a violation of `G^t` when
  the two endpoint labels support the chosen values. With a self-loop at each vertex, expand
  `A^k = (1 + (A - 1))^k` and use the binomial variance to bound the tails. Under the scale
  conditions below this gives a one-sided comparison of nearby walk lengths and a lower bound
  on the expected number of witnesses. The spectral estimate controls the variance, and
  Cauchy–Schwarz bounds the probability that a witness occurs.

## References

* I. Dinur, *The PCP theorem by gap amplification*, Journal of the ACM 54(3), 2007, Lemma 1.6;
  preprint ECCC TR05-046, <https://eccc.weizmann.ac.il/report/2005/046/>.
-/

@[expose] public section

set_option autoImplicit false

namespace DinurGraphPowering

open MathlibExt.Combinatorics

/-- **Endpoint of a port walk.** `walkEnd G t u w` is the vertex reached from `u` by following the
outgoing ports `w 0, …, w (t - 1)`: `walkEnd G 0 u w = u` and
`walkEnd G (t + 1) u w = walkEnd G t (G.graph.rot (u, w 0)).1 (fun i => w i.succ)`. -/
def walkEnd {V S : Type*} {d : ℕ} (G : ConstraintGraph V d S) :
    (t : ℕ) → V → (Fin t → Fin d) → V
  | 0, u, _ => u
  | t + 1, u, w => walkEnd G t (G.graph.rot (u, w 0)).1 (fun i => w i.succ)

/-- **Walk neighborhood.** `inNeighborhood G r u x` holds when a port walk of exactly `r` steps
from `u` ends at `x`: `∃ w : Fin r → Fin d, walkEnd G r u w = x`. -/
def inNeighborhood {V S : Type*} {d : ℕ} (G : ConstraintGraph V d S)
    (r : ℕ) (u x : V) : Prop :=
  ∃ w : Fin r → Fin d, walkEnd G r u w = x

/-- **Powered alphabet.** A label of the powered graph `G^t` is a map
`(Fin ((t + 1) / 2) → Fin d) → S`, with one coordinate in `S` for each port walk of
`⌈t/2⌉ = (t + 1) / 2` steps. -/
abbrev PoweredAlphabet (d t : ℕ) (S : Type*) :=
  (Fin ((t + 1) / 2) → Fin d) → S

/-- **Powered constraint.** With `r = (t + 1) / 2`, labels `a` at `u` and `b` at `v` satisfy the
powered constraint when some assignment `f : V → S` agrees with both,
`f (walkEnd G r u w) = a w` and `f (walkEnd G r v w) = b w` for every port walk `w`, and satisfies
`G.constraint e (f e.1) (f (G.graph.rot e).1)` for every port `e` with
`inNeighborhood G r u e.1` and `inNeighborhood G r v (G.graph.rot e).1`, that is, every constraint
of `G` between the two neighborhoods. -/
def poweredConstraint {V S : Type*} {d : ℕ} (G : ConstraintGraph V d S)
    (t : ℕ) (u v : V) (a b : PoweredAlphabet d t S) : Prop :=
  ∃ f : V → S,
    (∀ w, f (walkEnd G ((t + 1) / 2) u w) = a w) ∧
    (∀ w, f (walkEnd G ((t + 1) / 2) v w) = b w) ∧
    ∀ e : V × Fin d,
      inNeighborhood G ((t + 1) / 2) u e.1 →
      inNeighborhood G ((t + 1) / 2) v (G.graph.rot e).1 →
      G.constraint e (f e.1) (f (G.graph.rot e).1)

open Classical in
/-- **Minimum violation fraction.** For a relation `sat : A → E → Prop` with `E` finite, the
infimum over `a : A` of `#{e | ¬ sat a e} / #E`. -/
noncomputable def minimumViolationFraction {A E : Type*} [Fintype E]
    (sat : A → E → Prop) : ℝ :=
  sInf (Set.range fun a : A =>
    ((Finset.univ.filter fun e : E => ¬ sat a e).card : ℝ) / Fintype.card E)

/-- **Unsatisfiability of a constraint graph.** `unsat G` is the infimum over assignments
`a : V → S` of `#{e : V × Fin d | ¬ G.constraint e (a e.1) (a (G.graph.rot e).1)} / (#V * d)`,
the fraction of violated constraints over all ports. -/
noncomputable def unsat {V S : Type*} [Fintype V] {d : ℕ}
    (G : ConstraintGraph V d S) : ℝ :=
  minimumViolationFraction fun (a : V → S) (e : V × Fin d) =>
    G.constraint e (a e.1) (a (G.graph.rot e).1)

/-- **Unsatisfiability of the powered graph.** `poweredUnsat G t` is the infimum over labelings
`a : V → PoweredAlphabet d t S` of the fraction of pairs `(u, w)`, with `w : Fin t → Fin d` a
`t`-step port walk from `u`, for which
`poweredConstraint G t u (walkEnd G t u w) (a u) (a (walkEnd G t u w))` fails; there are
`#V * d ^ t` such pairs, one for each edge of `G^t`. -/
noncomputable def poweredUnsat {V S : Type*} [Fintype V] {d : ℕ}
    (G : ConstraintGraph V d S) (t : ℕ) : ℝ :=
  minimumViolationFraction
    fun (a : V → PoweredAlphabet d t S) (e : V × (Fin t → Fin d)) =>
      poweredConstraint G t e.1 (walkEnd G t e.1 e.2)
        (a e.1) (a (walkEnd G t e.1 e.2))


open Finset Matrix

section Walks

variable {V S : Type*} {d : ℕ}

/-- A sum over port sequences of length `k + 1` splits off the first port. -/
private lemma sum_ports_succ {k : ℕ} (φ : (Fin (k + 1) → Fin d) → ℝ) :
    ∑ w, φ w = ∑ p : Fin d, ∑ w' : Fin k → Fin d, φ (Fin.cons p w') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin d)
    (fun x => φ (Fin.cons x.1 x.2)) φ fun _ => rfl).symm

private lemma walkEnd_cons (G : ConstraintGraph V d S) {k : ℕ} (u : V) (p : Fin d)
    (w : Fin k → Fin d) :
    walkEnd G (k + 1) u (Fin.cons p w) = walkEnd G k (G.graph.rot (u, p)).1 w := rfl

/-- The `i`-th port of a walk, as an edge `(vertex, port)`; `p₀` is a default port. -/
private def edgeAt (G : ConstraintGraph V d S) (p₀ : Fin d) :
    (t : ℕ) → V → (Fin t → Fin d) → ℕ → V × Fin d
  | 0, u, _, _ => (u, p₀)
  | _ + 1, u, w, 0 => (u, w 0)
  | t + 1, u, w, i + 1 => edgeAt G p₀ t (G.graph.rot (u, w 0)).1 (fun j => w j.succ) i

private lemma edgeAt_cons_zero (G : ConstraintGraph V d S) (p₀ : Fin d) {t : ℕ} (u : V)
    (p : Fin d) (w : Fin t → Fin d) : edgeAt G p₀ (t + 1) u (Fin.cons p w) 0 = (u, p) := rfl

private lemma edgeAt_cons_succ (G : ConstraintGraph V d S) (p₀ : Fin d) {t : ℕ} (u : V)
    (p : Fin d) (w : Fin t → Fin d) (i : ℕ) :
    edgeAt G p₀ (t + 1) u (Fin.cons p w) (i + 1) = edgeAt G p₀ t (G.graph.rot (u, p)).1 w i :=
  rfl

variable [Fintype V] [DecidableEq V]

/-- Summing a function of the endpoint over all port walks applies a power of the adjacency
matrix. -/
private lemma sum_walkEnd (G : ConstraintGraph V d S) (k : ℕ) (φ : V → ℝ) (x : V) :
    ∑ w : Fin k → Fin d, φ (walkEnd G k x w) = (G.graph.adjMatrix ^ k *ᵥ φ) x := by
  induction k generalizing x with
  | zero => simp [walkEnd]
  | succ k ih =>
    rw [sum_ports_succ, pow_succ', ← mulVec_mulVec, RotationMap.adjMatrix_mulVec_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [walkEnd_cons]
    exact ih _

private lemma adjPow_apply (G : ConstraintGraph V d S) (k : ℕ) (x v : V) :
    (G.graph.adjMatrix ^ k) x v =
      ∑ w : Fin k → Fin d, if walkEnd G k x w = v then (1 : ℝ) else 0 := by
  rw [sum_walkEnd G k (fun u => if u = v then (1 : ℝ) else 0)]
  simp [mulVec, dotProduct]

private lemma adjPow_symm (G : ConstraintGraph V d S) (k : ℕ) (x v : V) :
    (G.graph.adjMatrix ^ k) x v = (G.graph.adjMatrix ^ k) v x := by
  have h : (G.graph.adjMatrix ^ k)ᵀ = G.graph.adjMatrix ^ k := by
    rw [transpose_pow, RotationMap.adjMatrix_transpose]
  exact congrFun (congrFun h v) x

private lemma adjPow_nonneg (G : ConstraintGraph V d S) (k : ℕ) (x v : V) :
    0 ≤ (G.graph.adjMatrix ^ k) x v := by
  rw [adjPow_apply]
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

private lemma adjPow_row_sum (G : ConstraintGraph V d S) (k : ℕ) (x : V) :
    ∑ v, (G.graph.adjMatrix ^ k) x v = (d : ℝ) ^ k := by
  have h := sum_walkEnd G k (fun _ => (1 : ℝ)) x
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_pow] at h
  rw [h]
  simp [mulVec, dotProduct]

private lemma adjPow_col_sum (G : ConstraintGraph V d S) (k : ℕ) (x : V) :
    ∑ v, (G.graph.adjMatrix ^ k) v x = (d : ℝ) ^ k := by
  simp_rw [adjPow_symm G k _ x]
  exact adjPow_row_sum G k x

private lemma adjPow_mulVec_const (G : ConstraintGraph V d S) (k : ℕ) (c : ℝ) (x : V) :
    (G.graph.adjMatrix ^ k *ᵥ fun _ => c) x = (d : ℝ) ^ k * c := by
  simp only [mulVec, dotProduct, ← Finset.sum_mul, adjPow_row_sum]

private lemma exists_walk_of_adjPow_ne_zero (G : ConstraintGraph V d S) {k : ℕ} {x u : V}
    (h : (G.graph.adjMatrix ^ k) x u ≠ 0) : ∃ w, walkEnd G k u w = x := by
  rw [adjPow_symm, adjPow_apply] at h
  obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨w, by by_contra hc; simp [hc] at hw⟩

private lemma sum_rot_eq (G : ConstraintGraph V d S) (H : V → ℝ) (u : V) :
    ∑ p : Fin d, H (G.graph.rot (u, p)).1 = ∑ u', G.graph.adjMatrix u u' * H u' := by
  rw [← RotationMap.adjMatrix_mulVec_apply]
  rfl

end Walks

section Markov

variable {V S : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **Markov property at one position.** Summing over all walks a weight that depends on the
start, the `i`-th edge and the end factors through powers of the adjacency matrix. -/
private lemma sum_edgeAt (G : ConstraintGraph V d S) (p₀ : Fin d) :
    ∀ (i t : ℕ), i < t → ∀ (α : V → V × Fin d → ℝ) (β : V × Fin d → V → ℝ),
      ∑ u, ∑ w : Fin t → Fin d,
          α u (edgeAt G p₀ t u w i) * β (edgeAt G p₀ t u w i) (walkEnd G t u w) =
        ∑ x, ∑ p : Fin d, (∑ u, (G.graph.adjMatrix ^ i) u x * α u (x, p)) *
          (G.graph.adjMatrix ^ (t - 1 - i) *ᵥ β (x, p)) (G.graph.rot (x, p)).1 := by
  intro i
  induction i with
  | zero =>
    intro t ht α β
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hrhs : ∀ x (p : Fin d),
        (∑ u, (G.graph.adjMatrix ^ 0) u x * α u (x, p)) = α x (x, p) := by
      intro x p
      simp [Matrix.one_apply]
    simp only [hrhs, Nat.add_sub_cancel, Nat.sub_zero]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [sum_ports_succ]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [edgeAt_cons_zero, walkEnd_cons, ← Finset.mul_sum]
    rw [sum_walkEnd]
  | succ i ih =>
    intro t ht α β
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have h2 := ih t (by omega) (fun u' e => ∑ u, G.graph.adjMatrix u u' * α u e) β
    calc ∑ u, ∑ w : Fin (t + 1) → Fin d,
          α u (edgeAt G p₀ (t + 1) u w (i + 1)) *
            β (edgeAt G p₀ (t + 1) u w (i + 1)) (walkEnd G (t + 1) u w)
        = ∑ u, ∑ u', G.graph.adjMatrix u u' * ∑ w : Fin t → Fin d,
            α u (edgeAt G p₀ t u' w i) * β (edgeAt G p₀ t u' w i) (walkEnd G t u' w) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [sum_ports_succ]
          simp only [edgeAt_cons_succ, walkEnd_cons]
          exact sum_rot_eq G (fun u' => ∑ w : Fin t → Fin d,
            α u (edgeAt G p₀ t u' w i) * β (edgeAt G p₀ t u' w i) (walkEnd G t u' w)) u
      _ = ∑ u', ∑ w : Fin t → Fin d,
            (∑ u, G.graph.adjMatrix u u' * α u (edgeAt G p₀ t u' w i)) *
              β (edgeAt G p₀ t u' w i) (walkEnd G t u' w) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u' _ => ?_
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          ring
      _ = _ := by
          rw [h2]
          have he : t + 1 - 1 - (i + 1) = t - 1 - i := by omega
          rw [he]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
          congr 1
          simp only [pow_succ', Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
          ring

/-- **Markov property from a fixed start.** -/
private lemma sum_edgeAt_start (G : ConstraintGraph V d S) (p₀ : Fin d) (j t : ℕ) (hj : j < t)
    (y : V) (ψ : V × Fin d → ℝ) :
    ∑ w : Fin t → Fin d, ψ (edgeAt G p₀ t y w j) =
      (d : ℝ) ^ (t - 1 - j) * (G.graph.adjMatrix ^ j *ᵥ fun x => ∑ p, ψ (x, p)) y := by
  have h := sum_edgeAt G p₀ j t hj (fun u e => if u = y then ψ e else 0) (fun _ _ => 1)
  simp only [mul_one] at h
  rw [Finset.sum_eq_single y (fun u _ hu => by simp [hu]) (by simp)] at h
  simp only [↓reduceIte] at h
  rw [h]
  simp only [adjPow_mulVec_const, mul_one]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mulVec, dotProduct,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
  ring

/-- **Markov property at two positions.** -/
private lemma sum_edgeAt_pair (G : ConstraintGraph V d S) (p₀ : Fin d) :
    ∀ (i t i' : ℕ), i < i' → i' < t → ∀ (φ ψ : V × Fin d → ℝ),
      ∑ u, ∑ w : Fin t → Fin d, φ (edgeAt G p₀ t u w i) * ψ (edgeAt G p₀ t u w i') =
        (d : ℝ) ^ i * (d : ℝ) ^ (t - 1 - i') * ∑ x, ∑ p : Fin d, φ (x, p) *
          (G.graph.adjMatrix ^ (i' - i - 1) *ᵥ fun x' => ∑ p', ψ (x', p'))
            (G.graph.rot (x, p)).1 := by
  intro i
  induction i with
  | zero =>
    intro t i' hi hit φ ψ
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, i' = j + 1 := ⟨i' - 1, by omega⟩
    rw [show t + 1 - 1 - (j + 1) = t - 1 - j by omega, show j + 1 - 0 - 1 = j by omega,
      pow_zero, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [sum_ports_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [edgeAt_cons_zero, edgeAt_cons_succ, ← Finset.mul_sum]
    rw [sum_edgeAt_start G p₀ j t (by omega)]
    ring
  | succ i ih =>
    intro t i' hi hit φ ψ
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, i' = j + 1 := ⟨i' - 1, by omega⟩
    have hcol : ∀ u', ∑ u, G.graph.adjMatrix u u' = (d : ℝ) := fun u' => by
      simpa using adjPow_col_sum G 1 u'
    have step : ∑ u, ∑ w : Fin (t + 1) → Fin d,
        φ (edgeAt G p₀ (t + 1) u w (i + 1)) * ψ (edgeAt G p₀ (t + 1) u w (j + 1)) =
        (d : ℝ) * ∑ u', ∑ w : Fin t → Fin d,
          φ (edgeAt G p₀ t u' w i) * ψ (edgeAt G p₀ t u' w j) := by
      calc _ = ∑ u, ∑ u', G.graph.adjMatrix u u' * ∑ w : Fin t → Fin d,
              φ (edgeAt G p₀ t u' w i) * ψ (edgeAt G p₀ t u' w j) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [sum_ports_succ]
            simp only [edgeAt_cons_succ]
            exact sum_rot_eq G (fun u' => ∑ w : Fin t → Fin d,
              φ (edgeAt G p₀ t u' w i) * ψ (edgeAt G p₀ t u' w j)) u
        _ = _ := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u' _ => ?_
            rw [← Finset.sum_mul, hcol]
    rw [step, ih t j (by omega) (by omega),
      show t + 1 - 1 - (j + 1) = t - 1 - j by omega,
      show j + 1 - (i + 1) - 1 = j - i - 1 by omega, pow_succ]
    ring

end Markov

section Spectral

open MathlibExt.Combinatorics.SpectralExpander

variable {V S : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

private lemma sum_adj_mulVec (G : ConstraintGraph V d S) (y : V → ℝ) :
    ∑ v, (G.graph.adjMatrix *ᵥ y) v = d * ∑ v, y v := by
  have h1 : ∑ v, (G.graph.adjMatrix *ᵥ y) v = (1 : V → ℝ) ⬝ᵥ (G.graph.adjMatrix *ᵥ y) := by
    simp [dotProduct]
  rw [h1, dotProduct_mulVec, ← mulVec_transpose, RotationMap.adjMatrix_transpose,
    RotationMap.adjMatrix_mulVec_one, smul_dotProduct, one_dotProduct]
  simp [Fintype.card_fin]

private lemma sum_adjPow_mulVec (G : ConstraintGraph V d S) (k : ℕ) (y : V → ℝ) :
    ∑ v, (G.graph.adjMatrix ^ k *ᵥ y) v = (d : ℝ) ^ k * ∑ v, y v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, sum_adj_mulVec, ih]
    ring

private lemma spectral_pow (G : ConstraintGraph V d S) {lam : ℝ}
    (h : IsSpectralBound G.graph.adjMatrix lam) (k : ℕ) (y : V → ℝ) (hy : ∑ v, y v = 0) :
    (G.graph.adjMatrix ^ k *ᵥ y) ⬝ᵥ (G.graph.adjMatrix ^ k *ᵥ y) ≤
      (lam ^ 2) ^ k * (y ⬝ᵥ y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : ∑ v, (G.graph.adjMatrix ^ k *ᵥ y) v = 0 := by
      rw [sum_adjPow_mulVec, hy, mul_zero]
    rw [pow_succ', ← mulVec_mulVec]
    calc _ ≤ lam ^ 2 * ((G.graph.adjMatrix ^ k *ᵥ y) ⬝ᵥ (G.graph.adjMatrix ^ k *ᵥ y)) :=
          h _ hs
      _ ≤ lam ^ 2 * ((lam ^ 2) ^ k * (y ⬝ᵥ y)) := mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = _ := by ring

omit [DecidableEq V] in
private lemma dotProduct_self_nonneg' (y : V → ℝ) : 0 ≤ y ⬝ᵥ y :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)

private lemma quad_le_of_sum_zero (G : ConstraintGraph V d S) {lam : ℝ} (hlam : 0 ≤ lam)
    (h : IsSpectralBound G.graph.adjMatrix lam) (k : ℕ) (y : V → ℝ) (hy : ∑ v, y v = 0) :
    y ⬝ᵥ (G.graph.adjMatrix ^ k *ᵥ y) ≤ lam ^ k * (y ⬝ᵥ y) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y (G.graph.adjMatrix ^ k *ᵥ y)
  have h2 := spectral_pow G h k y hy
  have hyy := dotProduct_self_nonneg' y
  have e1 : (∑ i, y i ^ 2) = y ⬝ᵥ y := by simp [dotProduct, sq]
  have e2 : (∑ i, (G.graph.adjMatrix ^ k *ᵥ y) i ^ 2) =
      (G.graph.adjMatrix ^ k *ᵥ y) ⬝ᵥ (G.graph.adjMatrix ^ k *ᵥ y) := by
    simp [dotProduct, sq]
  have e3 : (∑ i, y i * (G.graph.adjMatrix ^ k *ᵥ y) i) =
      y ⬝ᵥ (G.graph.adjMatrix ^ k *ᵥ y) := rfl
  rw [e1, e2, e3] at hcs
  have hsq : (y ⬝ᵥ (G.graph.adjMatrix ^ k *ᵥ y)) ^ 2 ≤ (lam ^ k * (y ⬝ᵥ y)) ^ 2 :=
    calc _ ≤ (y ⬝ᵥ y) * ((G.graph.adjMatrix ^ k *ᵥ y) ⬝ᵥ (G.graph.adjMatrix ^ k *ᵥ y)) := hcs
      _ ≤ (y ⬝ᵥ y) * ((lam ^ 2) ^ k * (y ⬝ᵥ y)) := mul_le_mul_of_nonneg_left h2 hyy
      _ = _ := by ring
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- **Quadratic form of a power of a spectral expander.** -/
private lemma quad_le [Nonempty V] (G : ConstraintGraph V d S) {lam : ℝ} (hlam : 0 ≤ lam)
    (h : IsSpectralBound G.graph.adjMatrix lam) (k : ℕ) (z : V → ℝ) :
    z ⬝ᵥ (G.graph.adjMatrix ^ k *ᵥ z) ≤
      (d : ℝ) ^ k * (∑ v, z v) ^ 2 / Fintype.card V + lam ^ k * (z ⬝ᵥ z) := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  set c := (∑ v, z v) / n with hc
  have hsumz : ∑ v, z v = n * c := by rw [hc]; field_simp
  set y : V → ℝ := fun v => z v - c with hy
  have hysum : ∑ v, y v = 0 := by
    simp only [hy, Finset.sum_sub_distrib, Finset.sum_const, card_univ, nsmul_eq_mul, hsumz]
    rw [← hn_def]
    ring
  have hs : ∑ v, (G.graph.adjMatrix ^ k *ᵥ y) v = 0 := by
    rw [sum_adjPow_mulVec, hysum, mul_zero]
  have hz : z = y + fun _ => c := by
    funext v
    simp [hy]
  have hAz : G.graph.adjMatrix ^ k *ᵥ z =
      G.graph.adjMatrix ^ k *ᵥ y + fun _ => (d : ℝ) ^ k * c := by
    conv_lhs => rw [hz]
    rw [mulVec_add]
    congr 1
    funext v
    exact adjPow_mulVec_const G k c v
  have e1 : ∑ v, z v * (G.graph.adjMatrix ^ k *ᵥ y) v = y ⬝ᵥ (G.graph.adjMatrix ^ k *ᵥ y) := by
    have : ∀ v, z v * (G.graph.adjMatrix ^ k *ᵥ y) v =
        y v * (G.graph.adjMatrix ^ k *ᵥ y) v + c * (G.graph.adjMatrix ^ k *ᵥ y) v := fun v => by
      simp only [hy]
      ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hs, mul_zero, add_zero]
    rfl
  have e2 : y ⬝ᵥ y = z ⬝ᵥ z - n * c ^ 2 := by
    have : ∀ v, y v * y v = z v * z v - 2 * c * z v + c ^ 2 := fun v => by
      simp only [hy]
      ring
    simp only [dotProduct, this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, card_univ, nsmul_eq_mul, hsumz]
    rw [← hn_def]
    ring
  have hq := quad_le_of_sum_zero G hlam h k y hysum
  have hlk : 0 ≤ lam ^ k := pow_nonneg hlam k
  have hmain : z ⬝ᵥ (G.graph.adjMatrix ^ k *ᵥ z) =
      y ⬝ᵥ (G.graph.adjMatrix ^ k *ᵥ y) + (d : ℝ) ^ k * c * (n * c) := by
    rw [hAz]
    simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [show (∑ v, z v * ((d : ℝ) ^ k * c)) = (d : ℝ) ^ k * c * ∑ v, z v by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring, hsumz]
    rw [e1]
    rfl
  rw [hmain, hsumz]
  have hcn : (d : ℝ) ^ k * (n * c) ^ 2 / n = (d : ℝ) ^ k * c * (n * c) := by
    field_simp
  rw [hcn, e2] at *
  nlinarith [mul_nonneg hlk (mul_nonneg hn.le (sq_nonneg c))]

end Spectral

section Binomial

/-- The variance of the binomial distribution, from the Bernstein polynomials. -/
private lemma bern_var (r : ℕ) (p : ℝ) :
    ∑ j ∈ range (r + 1), ((r : ℝ) * p - j) ^ 2 * ((r.choose j : ℝ) * p ^ j * (1 - p) ^ (r - j)) =
      r * p * (1 - p) := by
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.variance ℝ r)
  simpa [bernsteinPolynomial, Polynomial.eval_finsetSum, nsmul_eq_mul] using h

private lemma bern_weight {d : ℝ} (hd : 0 < d) {r j : ℕ} (hj : j ≤ r) :
    ((d - 1) / d) ^ j * (1 - (d - 1) / d) ^ (r - j) = (d - 1) ^ j / d ^ r := by
  have h1 : 1 - (d - 1) / d = 1 / d := by field_simp; ring
  rw [h1, div_pow, _root_.one_div_pow, div_mul_div_comm, mul_one, ← pow_add, Nat.add_sub_cancel' hj]

/-- **Chebyshev tail bound.** Binomial weights far from the mean carry little mass. -/
private lemma tail_le {d : ℝ} (hd : 1 ≤ d) (r : ℕ) {s : ℝ} (hs : 0 < s) (β : ℕ → ℝ)
    (hβ1 : ∀ j, β j ≤ (d - 1) ^ j) :
    ∑ j ∈ (range (r + 1)).filter (fun j : ℕ => ¬ |(j : ℝ) - (d - 1) / d * r| ≤ s),
        (r.choose j : ℝ) * β j / d ^ r ≤
      r * ((d - 1) / d) * (1 - (d - 1) / d) / s ^ 2 := by
  have hd0 : 0 < d := by linarith
  have hd1 : 0 ≤ d - 1 := by linarith
  have hp0 : 0 ≤ (d - 1) / d := div_nonneg hd1 hd0.le
  have hp1 : 0 ≤ 1 - (d - 1) / d := by
    rw [sub_nonneg, div_le_one hd0]
    linarith
  rw [← bern_var r ((d - 1) / d), Finset.sum_div]
  have hterm : ∀ j ∈ range (r + 1), 0 ≤ ((r : ℝ) * ((d - 1) / d) - j) ^ 2 *
      ((r.choose j : ℝ) * ((d - 1) / d) ^ j * (1 - (d - 1) / d) ^ (r - j)) / s ^ 2 :=
    fun j _ => div_nonneg (mul_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)) (pow_nonneg hp1 _)))
      (sq_nonneg _)
  refine le_trans (Finset.sum_le_sum fun j hj => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j hj _ => hterm j hj)
  rw [Finset.mem_filter, Finset.mem_range] at hj
  rw [mul_assoc, bern_weight hd0 (by omega)]
  have hs2 : s ^ 2 ≤ ((r : ℝ) * ((d - 1) / d) - j) ^ 2 := by
    have h1 : s < |(j : ℝ) - (d - 1) / d * r| := lt_of_not_ge hj.2
    rw [← sq_abs (((r : ℝ) * ((d - 1) / d) - j)), abs_sub_comm, mul_comm]
    exact pow_le_pow_left₀ hs.le h1.le 2
  have hc : 0 ≤ (r.choose j : ℝ) := Nat.cast_nonneg _
  have hw : 0 ≤ (r.choose j : ℝ) * ((d - 1) ^ j / d ^ r) := by positivity
  rw [le_div_iff₀ (by positivity)]
  calc (r.choose j : ℝ) * β j / d ^ r * s ^ 2
      ≤ (r.choose j : ℝ) * ((d - 1) ^ j / d ^ r) * s ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (hβ1 j) (by positivity)) hc
    _ ≤ (r.choose j : ℝ) * ((d - 1) ^ j / d ^ r) * ((r : ℝ) * ((d - 1) / d) - j) ^ 2 :=
        mul_le_mul_of_nonneg_left hs2 hw
    _ = _ := by ring

private lemma choose_ratio {d : ℝ} (hd : 0 < d) (k j : ℕ) (hj : j ≤ k + 1) :
    (k.choose j : ℝ) / d ^ k * (k + 1) =
      ((k + 1).choose j : ℝ) / d ^ (k + 1) * (d * ((k : ℝ) + 1 - j)) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq k j)
  push_cast [Nat.cast_sub hj] at h
  rw [pow_succ]
  field_simp
  linarith [h]

private lemma ratio_down {d : ℝ} (hd : 1 ≤ d) {r m j : ℕ} {s ε : ℝ} (hs : 0 ≤ s) (hε1 : ε ≤ 1)
    (hε : d * (s + m) ≤ ε * r) (hj : d * j ≤ (d - 1) * r + d * s) :
    ∀ m' ≤ m, (1 - ε) ^ m' * ((r.choose j : ℝ) / d ^ r) ≤
      ((r - m').choose j : ℝ) / d ^ (r - m')
  | 0, _ => by simp
  | m' + 1, hm => by
    have ih := ratio_down hd hs hε1 hε hj m' (by omega)
    have hd0 : 0 < d := by linarith
    have hmr : (m : ℝ) ≤ r := by nlinarith
    have hmr' : m' + 1 ≤ r := by
      have : ((m' + 1 : ℕ) : ℝ) ≤ r := le_trans (by exact_mod_cast hm) hmr
      exact_mod_cast this
    set k := r - (m' + 1) with hk
    have hk1 : r - m' = k + 1 := by omega
    rw [hk1] at ih
    have hkr : ((k : ℝ) + 1) = r - m' := by
      have : ((k + 1 : ℕ) : ℝ) = ((r - m' : ℕ) : ℝ) := by rw [hk1]
      push_cast [Nat.cast_sub (by omega : m' ≤ r)] at this
      exact this
    have hm'm : (m' : ℝ) + 1 ≤ m := by exact_mod_cast hm
    -- the key estimate `d (k + 1 - j) ≥ (1 - ε) (k + 1)`
    have hkey : (1 - ε) * ((k : ℝ) + 1) ≤ d * ((k : ℝ) + 1 - j) := by
      rw [hkr]
      nlinarith
    have hjk : j ≤ k + 1 := by
      have h1 : (0 : ℝ) ≤ d * ((k : ℝ) + 1 - j) :=
        le_trans (mul_nonneg (by linarith) (by positivity)) hkey
      have h2 : (j : ℝ) ≤ (k : ℝ) + 1 := by
        by_contra hc
        have hc' := lt_of_not_ge hc
        nlinarith
      exact_mod_cast h2
    have hcr := choose_ratio hd0 k j hjk
    have hR : 0 ≤ ((k + 1).choose j : ℝ) / d ^ (k + 1) := by positivity
    have hk0 : (0 : ℝ) < k + 1 := by positivity
    have step : (1 - ε) * (((k + 1).choose j : ℝ) / d ^ (k + 1)) ≤ (k.choose j : ℝ) / d ^ k := by
      have h3 : (1 - ε) * (((k + 1).choose j : ℝ) / d ^ (k + 1)) * ((k : ℝ) + 1) ≤
          (k.choose j : ℝ) / d ^ k * ((k : ℝ) + 1) := by
        rw [hcr]
        nlinarith
      exact le_of_mul_le_mul_right h3 hk0
    calc (1 - ε) ^ (m' + 1) * ((r.choose j : ℝ) / d ^ r)
        = (1 - ε) * ((1 - ε) ^ m' * ((r.choose j : ℝ) / d ^ r)) := by ring
      _ ≤ (1 - ε) * (((k + 1).choose j : ℝ) / d ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ ≤ _ := step

private lemma ratio_up {d : ℝ} (hd : 1 ≤ d) {r m j : ℕ} {s ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hε : d * (s + m) ≤ ε * r) (hj : (d - 1) * r - d * s ≤ d * j) (hjr : j ≤ r) :
    ∀ m' ≤ m, (1 - ε) ^ m' * ((r.choose j : ℝ) / d ^ r) ≤
      ((r + m').choose j : ℝ) / d ^ (r + m')
  | 0, _ => by simp
  | m' + 1, hm => by
    have ih := ratio_up hd hε0 hε1 hε hj hjr m' (by omega)
    have hd0 : 0 < d := by linarith
    set k := r + m' with hk
    have hjk : j ≤ k + 1 := by omega
    have hkr : (r : ℝ) ≤ k := by exact_mod_cast (show r ≤ k by omega)
    have hjr' : (j : ℝ) ≤ r := by exact_mod_cast hjr
    have hm'm : (k : ℝ) + 1 ≤ r + m := by
      have : k + 1 ≤ r + m := by omega
      exact_mod_cast this
    have hpos : 0 < d * ((k : ℝ) + 1 - j) := by
      apply mul_pos hd0
      linarith
    have hkey : (1 - ε) * (d * ((k : ℝ) + 1 - j)) ≤ (k : ℝ) + 1 := by
      have h1 : d * ((k : ℝ) + 1 - j) ≤ (1 + ε) * r := by nlinarith
      have h2 : (1 - ε) * (d * ((k : ℝ) + 1 - j)) ≤ (1 - ε) * ((1 + ε) * r) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have h3 : (0 : ℝ) ≤ r := by positivity
      nlinarith [mul_nonneg (mul_nonneg hε0 hε0) h3]
    have hcr := choose_ratio hd0 k j hjk
    have hR : 0 ≤ (k.choose j : ℝ) / d ^ k := by positivity
    have step : (1 - ε) * ((k.choose j : ℝ) / d ^ k) ≤ ((k + 1).choose j : ℝ) / d ^ (k + 1) := by
      have h3 : (1 - ε) * ((k.choose j : ℝ) / d ^ k) * (d * ((k : ℝ) + 1 - j)) ≤
          ((k + 1).choose j : ℝ) / d ^ (k + 1) * (d * ((k : ℝ) + 1 - j)) := by
        rw [← hcr]
        nlinarith
      exact le_of_mul_le_mul_right h3 hpos
    calc (1 - ε) ^ (m' + 1) * ((r.choose j : ℝ) / d ^ r)
        = (1 - ε) * ((1 - ε) ^ m' * ((r.choose j : ℝ) / d ^ r)) := by ring
      _ ≤ (1 - ε) * ((k.choose j : ℝ) / d ^ k) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ ≤ _ := step

/-- **Comparison of binomial mixtures.** Write `p = (d - 1) / d`. For `d ≥ 1`, `s > 0`,
`0 ≤ ε ≤ 1`, `m ε ≤ 1/2`, `d (s + m) ≤ ε r`, `|i - r| ≤ m` and `0 ≤ β j ≤ (d - 1)^j`,
the `i`-mixture is at least half the `r`-mixture after subtracting `r p (1 - p) / s²`
from the latter. -/
private lemma cmp_sum {d : ℝ} (hd : 1 ≤ d) {r m i : ℕ} {s ε : ℝ} (hs : 0 < s) (hε0 : 0 ≤ ε)
    (hεm : (m : ℝ) * ε ≤ 1 / 2) (hε1 : ε ≤ 1) (hε : d * (s + m) ≤ ε * r) (hi1 : r ≤ i + m)
    (hi2 : i ≤ r + m) (β : ℕ → ℝ) (hβ0 : ∀ j, 0 ≤ β j) (hβ1 : ∀ j, β j ≤ (d - 1) ^ j) :
    (1 / 2) * (∑ j ∈ range (r + 1), (r.choose j : ℝ) * β j / d ^ r -
        r * ((d - 1) / d) * (1 - (d - 1) / d) / s ^ 2) ≤
      ∑ j ∈ range (i + 1), (i.choose j : ℝ) * β j / d ^ i := by
  have hd0 : 0 < d := by linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not (range (r + 1))
    (fun j : ℕ => |(j : ℝ) - (d - 1) / d * r| ≤ s) (fun j => (r.choose j : ℝ) * β j / d ^ r)
  have htail := tail_le hd r hs β hβ1
  have hpr : d * ((d - 1) / d * r) = (d - 1) * r := by field_simp
  have hhalf : ∀ m' ≤ m, (1 / 2 : ℝ) ≤ (1 - ε) ^ m' := by
    intro m' hm'
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -ε by linarith) m'
    have h2 : (m' : ℝ) ≤ m := by exact_mod_cast hm'
    have h3 : (m' : ℝ) * ε ≤ m * ε := mul_le_mul_of_nonneg_right h2 hε0
    rw [← sub_eq_add_neg] at h1
    nlinarith
  have hgood : ∀ j ∈ (range (r + 1)).filter (fun j : ℕ => |(j : ℝ) - (d - 1) / d * r| ≤ s),
      j ≤ i ∧ (r.choose j : ℝ) * β j / d ^ r ≤ 2 * ((i.choose j : ℝ) * β j / d ^ i) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range, abs_le] at hj
    obtain ⟨hjr, hlo, hhi⟩ := hj
    have hup : d * j ≤ (d - 1) * r + d * s := by nlinarith
    have hdn : (d - 1) * r - d * s ≤ d * j := by nlinarith
    have hR : (1 / 2 : ℝ) * ((r.choose j : ℝ) / d ^ r) ≤ (i.choose j : ℝ) / d ^ i := by
      have hRr : 0 ≤ (r.choose j : ℝ) / d ^ r := by positivity
      rcases le_total i r with hir | hir
      · have h := ratio_down hd hs.le hε1 hε hup (r - i) (by omega)
        rw [show r - (r - i) = i by omega] at h
        nlinarith [hhalf (r - i) (by omega)]
      · have h := ratio_up hd hε0 hε1 hε hdn (by omega) (i - r) (by omega)
        rw [show r + (i - r) = i by omega] at h
        nlinarith [hhalf (i - r) (by omega)]
    refine ⟨?_, ?_⟩
    · rcases le_total r i with hri | hri
      · omega
      · have hmi : (r : ℝ) ≤ i + m := by exact_mod_cast hi1
        have : (j : ℝ) ≤ i := by nlinarith
        exact_mod_cast this
    · have hb := hβ0 j
      have e1 : (r.choose j : ℝ) * β j / d ^ r = (r.choose j : ℝ) / d ^ r * β j := by ring
      have e2 : (i.choose j : ℝ) * β j / d ^ i = (i.choose j : ℝ) / d ^ i * β j := by ring
      rw [e1, e2]
      nlinarith
  have hsum_good : ∑ j ∈ (range (r + 1)).filter (fun j : ℕ => |(j : ℝ) - (d - 1) / d * r| ≤ s),
      (r.choose j : ℝ) * β j / d ^ r ≤
        2 * ∑ j ∈ range (i + 1), (i.choose j : ℝ) * β j / d ^ i := by
    calc _ ≤ ∑ j ∈ (range (r + 1)).filter (fun j : ℕ => |(j : ℝ) - (d - 1) / d * r| ≤ s),
            2 * ((i.choose j : ℝ) * β j / d ^ i) :=
          Finset.sum_le_sum fun j hj => (hgood j hj).2
      _ = 2 * ∑ j ∈ (range (r + 1)).filter (fun j : ℕ => |(j : ℝ) - (d - 1) / d * r| ≤ s),
            (i.choose j : ℝ) * β j / d ^ i := by rw [Finset.mul_sum]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj => ?_) (fun j _ _ => by have := hβ0 j; positivity)) (by norm_num)
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hgood j hj).1)
  linarith

end Binomial

section Moments

open MathlibExt.Combinatorics.SpectralExpander

variable {V S : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

private lemma adjPow_expand (G : ConstraintGraph V d S) (k : ℕ) (g : V → ℝ) (x : V) :
    (G.graph.adjMatrix ^ k *ᵥ g) x =
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * ((G.graph.adjMatrix - 1) ^ j *ᵥ g) x := by
  have hA : G.graph.adjMatrix = (G.graph.adjMatrix - 1) + 1 := (sub_add_cancel _ _).symm
  conv_lhs => rw [hA]
  rw [(Commute.one_right (G.graph.adjMatrix - 1)).add_pow, Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_pow, mul_one, ← mulVec_mulVec, natCast_mulVec, mulVec_smul, Pi.smul_apply, smul_eq_mul]

private lemma sub_one_mulVec_bounds (G : ConstraintGraph V d S)
    (hloop : ∀ v : V, ∃ i : Fin d, (G.graph.rot (v, i)).1 = v) (h : V → ℝ) (c : ℝ)
    (h0 : ∀ v, 0 ≤ h v) (h1 : ∀ v, h v ≤ c) (v : V) :
    0 ≤ ((G.graph.adjMatrix - 1) *ᵥ h) v ∧
      ((G.graph.adjMatrix - 1) *ᵥ h) v ≤ ((d : ℝ) - 1) * c := by
  have hent : ∀ u, 0 ≤ (G.graph.adjMatrix - 1) v u := by
    intro u
    rw [Matrix.sub_apply, Matrix.one_apply]
    split_ifs with hvu
    · subst hvu
      obtain ⟨i, hi⟩ := hloop v
      have : (1 : ℝ) ≤ G.graph.adjMatrix v v := by
        unfold RotationMap.adjMatrix
        exact_mod_cast Finset.card_pos.mpr ⟨i, by simp [hi]⟩
      linarith
    · simpa using adjPow_nonneg G 1 v u
  have hrow : ∑ u, (G.graph.adjMatrix - 1) v u = (d : ℝ) - 1 := by
    simp only [Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.one_apply, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [show ∑ u, G.graph.adjMatrix v u = (d : ℝ) by simpa using adjPow_row_sum G 1 v]
  simp only [mulVec, dotProduct]
  constructor
  · exact Finset.sum_nonneg fun u _ => mul_nonneg (hent u) (h0 u)
  · calc ∑ u, (G.graph.adjMatrix - 1) v u * h u ≤ ∑ u, (G.graph.adjMatrix - 1) v u * c :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h1 u) (hent u)
      _ = ((d : ℝ) - 1) * c := by rw [← Finset.sum_mul, hrow]

private lemma subPow_bounds (G : ConstraintGraph V d S)
    (hloop : ∀ v : V, ∃ i : Fin d, (G.graph.rot (v, i)).1 = v) (g : V → ℝ)
    (hg0 : ∀ v, 0 ≤ g v) (hg1 : ∀ v, g v ≤ 1) :
    ∀ (j : ℕ) (v : V), 0 ≤ ((G.graph.adjMatrix - 1) ^ j *ᵥ g) v ∧
      ((G.graph.adjMatrix - 1) ^ j *ᵥ g) v ≤ ((d : ℝ) - 1) ^ j
  | 0, v => by simp [hg0 v, hg1 v]
  | j + 1, v => by
    rw [pow_succ', ← mulVec_mulVec, pow_succ']
    exact sub_one_mulVec_bounds G hloop _ (((d : ℝ) - 1) ^ j)
      (fun u => (subPow_bounds G hloop g hg0 hg1 j u).1)
      (fun u => (subPow_bounds G hloop g hg0 hg1 j u).2) v

/-- **Endpoint comparison.** Suppose every vertex has a self-loop, `0 ≤ g ≤ 1`, `d ≥ 1`,
`s > 0`, `0 ≤ ε ≤ 1`, `m ε ≤ 1/2`, `d (s + m) ≤ ε r` and `|i - r| ≤ m`. For
`p = (d - 1) / d`, the `i`-step average of `g` is at least half the difference between
the `r`-step average and `r p (1 - p) / s²`. -/
private lemma cmp_vertex (G : ConstraintGraph V d S)
    (hloop : ∀ v : V, ∃ i : Fin d, (G.graph.rot (v, i)).1 = v) (hd : 1 ≤ d) (g : V → ℝ)
    (hg0 : ∀ v, 0 ≤ g v) (hg1 : ∀ v, g v ≤ 1) (x : V) {r m i : ℕ} {s ε : ℝ} (hs : 0 < s)
    (hε0 : 0 ≤ ε) (hεm : (m : ℝ) * ε ≤ 1 / 2) (hε1 : ε ≤ 1) (hε : (d : ℝ) * (s + m) ≤ ε * r)
    (hi1 : r ≤ i + m) (hi2 : i ≤ r + m) :
    (1 / 2) * ((G.graph.adjMatrix ^ r *ᵥ g) x / (d : ℝ) ^ r -
        r * (((d : ℝ) - 1) / d) * (1 - ((d : ℝ) - 1) / d) / s ^ 2) ≤
      (G.graph.adjMatrix ^ i *ᵥ g) x / (d : ℝ) ^ i := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hb := subPow_bounds G hloop g hg0 hg1
  have h := cmp_sum hd' hs hε0 hεm hε1 hε hi1 hi2
    (fun j => ((G.graph.adjMatrix - 1) ^ j *ᵥ g) x) (fun j => (hb j x).1) (fun j => (hb j x).2)
  rw [adjPow_expand G r, adjPow_expand G i, Finset.sum_div, Finset.sum_div]
  exact h

open Classical in
/-- `agree G a s x u` is `1` when some walk of `⌈t/2⌉` steps from `u` to `x` carries the value `s`
in the label `a u`. -/
private noncomputable def agree (G : ConstraintGraph V d S) {t : ℕ}
    (a : V → PoweredAlphabet d t S) (s : S) (x u : V) : ℝ :=
  if ∃ w, walkEnd G ((t + 1) / 2) u w = x ∧ a u w = s then 1 else 0

omit [Fintype V] in
private lemma agree_nonneg (G : ConstraintGraph V d S) {t : ℕ} (a : V → PoweredAlphabet d t S)
    (s : S) (x u : V) : 0 ≤ agree G a s x u := by
  unfold agree
  split_ifs <;> norm_num

omit [Fintype V] in
private lemma agree_le_one (G : ConstraintGraph V d S) {t : ℕ} (a : V → PoweredAlphabet d t S)
    (s : S) (x u : V) : agree G a s x u ≤ 1 := by
  unfold agree
  split_ifs <;> norm_num

/-- **Plurality decoding.** At each `x`, some value has at least `1 / |S|` of the total
walk weight in endpoint support. Count every walk of `⌈t/2⌉` steps from `x` to `u` if
some walk of that length from `u` to `x` carries the value in the label at `u`. -/
private lemma exists_plurality [Fintype S] [Nonempty S] (G : ConstraintGraph V d S) {t : ℕ}
    (a : V → PoweredAlphabet d t S) :
    ∃ σ : V → S, ∀ x, (d : ℝ) ^ ((t + 1) / 2) / Fintype.card S ≤
      (G.graph.adjMatrix ^ ((t + 1) / 2) *ᵥ agree G a (σ x) x) x := by
  have hq : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have key : ∀ x, ∃ s : S, (d : ℝ) ^ ((t + 1) / 2) / Fintype.card S ≤
      (G.graph.adjMatrix ^ ((t + 1) / 2) *ᵥ agree G a s x) x := by
    intro x
    obtain ⟨s₀, -, hs₀⟩ := Finset.exists_max_image Finset.univ
      (fun s => (G.graph.adjMatrix ^ ((t + 1) / 2) *ᵥ agree G a s x) x) Finset.univ_nonempty
    refine ⟨s₀, ?_⟩
    have hsum : (d : ℝ) ^ ((t + 1) / 2) ≤
        ∑ s, (G.graph.adjMatrix ^ ((t + 1) / 2) *ᵥ agree G a s x) x := by
      simp only [mulVec, dotProduct]
      rw [Finset.sum_comm, ← adjPow_row_sum G ((t + 1) / 2) x]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [← Finset.mul_sum]
      by_cases hA : (G.graph.adjMatrix ^ ((t + 1) / 2)) x u = 0
      · rw [hA, zero_mul]
      · obtain ⟨w, hw⟩ := exists_walk_of_adjPow_ne_zero G hA
        have h1 : 1 ≤ ∑ s, agree G a s x u := by
          have : agree G a (a u w) x u = 1 := by
            unfold agree
            exact ite_eq_left ⟨w, hw, rfl⟩
          rw [← this]
          exact Finset.single_le_sum (fun s _ => agree_nonneg G a s x u) (Finset.mem_univ _)
        have := adjPow_nonneg G ((t + 1) / 2) x u
        nlinarith
    have hle : ∑ s, (G.graph.adjMatrix ^ ((t + 1) / 2) *ᵥ agree G a s x) x ≤
        Fintype.card S * (G.graph.adjMatrix ^ ((t + 1) / 2) *ᵥ agree G a s₀ x) x := by
      have := Finset.sum_le_card_nsmul Finset.univ
        (fun s => (G.graph.adjMatrix ^ ((t + 1) / 2) *ᵥ agree G a s x) x) _
        (fun s _ => hs₀ s (Finset.mem_univ s))
      simpa [nsmul_eq_mul] using this
    rw [div_le_iff₀ hq]
    linarith
  choose σ hσ using key
  exact ⟨σ, hσ⟩

private lemma sum_ind_eq_card (F : Finset (V × Fin d)) :
    ∑ x, ∑ p : Fin d, (if (x, p) ∈ F then (1 : ℝ) else 0) = F.card := by
  rw [← Fintype.sum_prod_type' (fun x p => if (x, p) ∈ F then (1 : ℝ) else 0)]
  simp

/-- **First moment.** -/
private lemma first_moment (G : ConstraintGraph V d S) (p₀ : Fin d) (F : Finset (V × Fin d))
    (Gf : V → V → ℝ) (t a K : ℕ) (hat : a + K ≤ t) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ i ∈ Ico a (a + K), ∀ x, c * (d : ℝ) ^ i ≤ (G.graph.adjMatrix ^ i *ᵥ Gf x) x ∧
      c * (d : ℝ) ^ (t - 1 - i) ≤ (G.graph.adjMatrix ^ (t - 1 - i) *ᵥ Gf x) x) :
    K * F.card * c ^ 2 * (d : ℝ) ^ (t - 1) ≤
      ∑ u, ∑ w : Fin t → Fin d, ∑ i ∈ Ico a (a + K),
        ((if edgeAt G p₀ t u w i ∈ F then (1 : ℝ) else 0) * Gf (edgeAt G p₀ t u w i).1 u) *
          Gf (G.graph.rot (edgeAt G p₀ t u w i)).1 (walkEnd G t u w) := by
  have hswap : ∀ (f : V → (Fin t → Fin d) → ℕ → ℝ),
      ∑ u, ∑ w : Fin t → Fin d, ∑ i ∈ Ico a (a + K), f u w i =
        ∑ i ∈ Ico a (a + K), ∑ u, ∑ w : Fin t → Fin d, f u w i := by
    intro f
    calc ∑ u, ∑ w : Fin t → Fin d, ∑ i ∈ Ico a (a + K), f u w i
        = ∑ u, ∑ i ∈ Ico a (a + K), ∑ w : Fin t → Fin d, f u w i :=
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap]
  have hcard : (Ico a (a + K)).card = K := by simp
  have hper : ∀ i ∈ Ico a (a + K), F.card * c ^ 2 * (d : ℝ) ^ (t - 1) ≤
      ∑ u, ∑ w : Fin t → Fin d,
        ((if edgeAt G p₀ t u w i ∈ F then (1 : ℝ) else 0) * Gf (edgeAt G p₀ t u w i).1 u) *
          Gf (G.graph.rot (edgeAt G p₀ t u w i)).1 (walkEnd G t u w) := by
    intro i hi
    have hit : i < t := by rw [Finset.mem_Ico] at hi; omega
    rw [sum_edgeAt G p₀ i t hit (fun u e => (if e ∈ F then (1 : ℝ) else 0) * Gf e.1 u)
      (fun e v => Gf (G.graph.rot e).1 v)]
    rw [← sum_ind_eq_card F, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    have hrw : (∑ u, (G.graph.adjMatrix ^ i) u x *
        ((if (x, p) ∈ F then (1 : ℝ) else 0) * Gf (x, p).1 u)) =
        (if (x, p) ∈ F then (1 : ℝ) else 0) * (G.graph.adjMatrix ^ i *ᵥ Gf x) x := by
      simp only [mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [adjPow_symm G i u x]
      ring
    rw [hrw]
    have h1 := (hc i hi x).1
    have h2 := (hc i hi (G.graph.rot (x, p)).1).2
    have hpow : (d : ℝ) ^ (t - 1) = (d : ℝ) ^ i * (d : ℝ) ^ (t - 1 - i) := by
      rw [← pow_add]
      congr 1
      omega
    have hdi : 0 ≤ (d : ℝ) ^ i := by positivity
    have hdj : 0 ≤ (d : ℝ) ^ (t - 1 - i) := by positivity
    split_ifs
    · rw [hpow]
      have := mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
      nlinarith
    · simp
  have := Finset.card_nsmul_le_sum (Ico a (a + K)) _ _ hper
  rw [hcard, nsmul_eq_mul] at this
  linarith

/-- The constraint-violation indicator is invariant under reversing edges. -/
private lemma sum_ind_rot (G : ConstraintGraph V d S) (F : Finset (V × Fin d))
    (hF : ∀ e, G.graph.rot e ∈ F ↔ e ∈ F) (h : V → ℝ) :
    ∑ x, ∑ p : Fin d, (if (x, p) ∈ F then (1 : ℝ) else 0) * h (G.graph.rot (x, p)).1 =
      ∑ x, (∑ p : Fin d, if (x, p) ∈ F then (1 : ℝ) else 0) * h x := by
  simp_rw [Finset.sum_mul]
  rw [← Fintype.sum_prod_type' (fun x p => (if (x, p) ∈ F then (1 : ℝ) else 0) *
      h (G.graph.rot (x, p)).1),
    ← Fintype.sum_prod_type' (fun x p => (if (x, p) ∈ F then (1 : ℝ) else 0) * h x)]
  simp only [Prod.mk.eta]
  have hperm := Equiv.sum_comp (Function.Involutive.toPerm G.graph.rot G.graph.rot_rot)
    (fun e => (if e ∈ F then (1 : ℝ) else 0) * h e.1)
  rw [← hperm]
  refine Finset.sum_congr rfl fun e _ => ?_
  change _ = (if G.graph.rot e ∈ F then (1 : ℝ) else 0) * h (G.graph.rot e).1
  rw [if_congr (hF e) rfl rfl]

private lemma geom_window {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (i a b : ℕ) :
    ∑ i' ∈ Ico a b, (if i < i' then ρ ^ (i' - i - 1) else 0) ≤ (1 - ρ)⁻¹ := by
  rw [← Finset.sum_filter]
  calc ∑ i' ∈ (Ico a b).filter (fun i' => i < i'), ρ ^ (i' - i - 1)
      ≤ ∑ i' ∈ Ico (i + 1) b, ρ ^ (i' - i - 1) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun i' hi' => ?_)
          (fun _ _ _ => by positivity)
        simp only [Finset.mem_filter, Finset.mem_Ico] at hi' ⊢
        omega
    _ = ∑ l ∈ range (b - (i + 1)), ρ ^ l := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        omega
    _ ≤ (1 - ρ)⁻¹ := by
        have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := b - (i + 1)) hρ0.le hρ1
        rwa [← Finset.range_eq_Ico, pow_zero, one_div] at h

private lemma alg_aux (E dk d F n lk : ℝ) (hd : 0 < d) (hn : 0 < n) (hdk : 0 < dk) :
    E * (dk * F ^ 2 / n + lk * (d * F)) = E * dk * d * F * (F / (n * d) + lk / dk) := by
  field_simp

/-- **Second moment.** For a jointly uniform pair of a start and a length-`t` port word,
equivalently a uniform start and fresh independent uniform ports, the count of visits to a
rotation-invariant set of marked ports in a length-`K` window has variance at most
`1 + 2 / (1 - λ / d)` times its mean under the stated spectral bound `0 < λ < d`. -/
private lemma second_moment [Nonempty V] (G : ConstraintGraph V d S) (p₀ : Fin d) (hd : 1 ≤ d)
    {lam : ℝ} (hlam : 0 < lam) (hlamd : lam < d) (hspec : IsSpectralBound G.graph.adjMatrix lam)
    (F : Finset (V × Fin d)) (hF : ∀ e, G.graph.rot e ∈ F ↔ e ∈ F) (t a K : ℕ)
    (hat : a + K ≤ t) :
    ∑ u, ∑ w : Fin t → Fin d,
        (∑ i ∈ Ico a (a + K), if edgeAt G p₀ t u w i ∈ F then (1 : ℝ) else 0) ^ 2 ≤
      (d : ℝ) ^ (t - 1) * F.card * K *
        (1 + K * (F.card / (Fintype.card V * d)) + 2 * (1 - lam / d)⁻¹) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set ρ := lam / (d : ℝ) with hρ
  have hρ0 : 0 < ρ := div_pos hlam hd0
  have hρ1 : ρ < 1 := (div_lt_one hd0).mpr hlamd
  set μ := (F.card : ℝ) / (Fintype.card V * d) with hμ
  set D := (d : ℝ) ^ (t - 1) * F.card with hD
  have hD0 : 0 ≤ D := by positivity
  set ind : V × Fin d → ℝ := fun e => if e ∈ F then (1 : ℝ) else 0 with hind
  -- expand the square
  have hexp : ∀ u (w : Fin t → Fin d),
      (∑ i ∈ Ico a (a + K), ind (edgeAt G p₀ t u w i)) ^ 2 =
        ∑ i ∈ Ico a (a + K), ∑ i' ∈ Ico a (a + K),
          ind (edgeAt G p₀ t u w i) * ind (edgeAt G p₀ t u w i') := by
    intro u w
    rw [sq, Finset.sum_mul_sum]
  change ∑ u, ∑ w : Fin t → Fin d, (∑ i ∈ Ico a (a + K), ind (edgeAt G p₀ t u w i)) ^ 2 ≤ _
  simp only [hexp]
  have hswap : ∑ u, ∑ w : Fin t → Fin d, ∑ i ∈ Ico a (a + K), ∑ i' ∈ Ico a (a + K),
      ind (edgeAt G p₀ t u w i) * ind (edgeAt G p₀ t u w i') =
      ∑ i ∈ Ico a (a + K), ∑ i' ∈ Ico a (a + K), ∑ u, ∑ w : Fin t → Fin d,
        ind (edgeAt G p₀ t u w i) * ind (edgeAt G p₀ t u w i') := by
    calc _ = ∑ u, ∑ i ∈ Ico a (a + K), ∑ w : Fin t → Fin d, ∑ i' ∈ Ico a (a + K),
          ind (edgeAt G p₀ t u w i) * ind (edgeAt G p₀ t u w i') :=
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ u, ∑ i ∈ Ico a (a + K), ∑ i' ∈ Ico a (a + K), ∑ w : Fin t → Fin d,
          ind (edgeAt G p₀ t u w i) * ind (edgeAt G p₀ t u w i') :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i ∈ Ico a (a + K), ∑ u, ∑ i' ∈ Ico a (a + K), ∑ w : Fin t → Fin d,
          ind (edgeAt G p₀ t u w i) * ind (edgeAt G p₀ t u w i') := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hswap]
  set z : V → ℝ := fun x => ∑ p : Fin d, ind (x, p) with hz
  have hzsum : ∑ x, z x = F.card := sum_ind_eq_card F
  have hzz : z ⬝ᵥ z ≤ d * F.card := by
    have hzle : ∀ x, z x ≤ d := fun x => by
      calc z x ≤ ∑ _p : Fin d, (1 : ℝ) :=
            Finset.sum_le_sum fun p _ => by simp only [hind]; split_ifs <;> norm_num
        _ = d := by simp
    have hz0 : ∀ x, 0 ≤ z x := fun x =>
      Finset.sum_nonneg fun p _ => by simp only [hind]; split_ifs <;> norm_num
    rw [← hzsum, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hzle x) (hz0 x)
  -- the diagonal terms
  have hdiag : ∀ i ∈ Ico a (a + K), ∑ u, ∑ w : Fin t → Fin d,
      ind (edgeAt G p₀ t u w i) * ind (edgeAt G p₀ t u w i) = D := by
    intro i hi
    have hit : i < t := by rw [Finset.mem_Ico] at hi; omega
    have h := sum_edgeAt G p₀ i t hit (fun _ e => ind e) (fun _ _ => 1)
    have hsq : ∀ e, ind e * ind e = ind e := fun e => by simp only [hind]; split_ifs <;> norm_num
    simp only [mul_one] at h
    simp only [hsq, h, adjPow_mulVec_const, mul_one, ← Finset.sum_mul]
    simp only [adjPow_col_sum, ← Finset.mul_sum, hD]
    have hp : (d : ℝ) ^ (t - 1) = (d : ℝ) ^ i * (d : ℝ) ^ (t - 1 - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hp, show ∑ x, ∑ p : Fin d, ind (x, p) = F.card from sum_ind_eq_card F]
    ring
  -- the off-diagonal terms
  have hoff : ∀ i i', i < i' → i' < t → ∑ u, ∑ w : Fin t → Fin d,
      ind (edgeAt G p₀ t u w i) * ind (edgeAt G p₀ t u w i') ≤ D * (μ + ρ ^ (i' - i - 1)) := by
    intro i i' hii' hi't
    rw [sum_edgeAt_pair G p₀ i t i' hii' hi't ind ind]
    rw [sum_ind_rot G F hF]
    have hq := quad_le G hlam.le hspec (i' - i - 1) z
    have hzq : ∑ x, (∑ p : Fin d, ind (x, p)) *
        (G.graph.adjMatrix ^ (i' - i - 1) *ᵥ fun x' => ∑ p', ind (x', p')) x =
        z ⬝ᵥ (G.graph.adjMatrix ^ (i' - i - 1) *ᵥ z) := rfl
    rw [hzq]
    set k := i' - i - 1 with hk
    have ht1 : t - 1 = i + (t - 1 - i') + k + 1 := by omega
    set E := (d : ℝ) ^ i * (d : ℝ) ^ (t - 1 - i') with hE
    have hE0 : 0 ≤ E := by positivity
    have hdt : (d : ℝ) ^ (t - 1) = E * (d : ℝ) ^ k * d := by
      rw [ht1, pow_succ, pow_add, pow_add]
    have hlk : 0 ≤ lam ^ k := pow_nonneg hlam.le k
    calc E * (z ⬝ᵥ (G.graph.adjMatrix ^ k *ᵥ z))
        ≤ E * ((d : ℝ) ^ k * (∑ v, z v) ^ 2 / Fintype.card V + lam ^ k * (z ⬝ᵥ z)) :=
          mul_le_mul_of_nonneg_left hq hE0
      _ ≤ E * ((d : ℝ) ^ k * (F.card : ℝ) ^ 2 / Fintype.card V + lam ^ k * (d * F.card)) := by
          rw [hzsum]
          exact mul_le_mul_of_nonneg_left
            (by linarith [mul_le_mul_of_nonneg_left hzz hlk]) hE0
      _ = D * (μ + ρ ^ k) := by
          rw [hD, hdt, hμ, hρ, div_pow]
          exact alg_aux E _ _ _ _ _ hd0 hn (by positivity)
  -- assemble
  have hbound : ∀ i ∈ Ico a (a + K), ∀ i' ∈ Ico a (a + K),
      ∑ u, ∑ w : Fin t → Fin d, ind (edgeAt G p₀ t u w i) * ind (edgeAt G p₀ t u w i') ≤
        D * ((if i = i' then 1 else 0) + μ + (if i < i' then ρ ^ (i' - i - 1) else 0) +
          (if i' < i then ρ ^ (i - i' - 1) else 0)) := by
    intro i hi i' hi'
    have hit : i < t := by rw [Finset.mem_Ico] at hi; omega
    have hi't : i' < t := by rw [Finset.mem_Ico] at hi'; omega
    have hμ0 : 0 ≤ μ := by positivity
    rcases lt_trichotomy i i' with h | h | h
    · rw [ite_eq_right h.ne, ite_eq_left h, ite_eq_right (by omega)]
      have := hoff i i' h hi't
      linarith
    · subst h
      rw [ite_eq_left rfl, ite_eq_right (lt_irrefl _), hdiag i hi]
      nlinarith
    · rw [ite_eq_right h.ne', ite_eq_right (by omega), ite_eq_left h]
      have := hoff i' i h hit
      have hc : ∑ u, ∑ w : Fin t → Fin d, ind (edgeAt G p₀ t u w i) * ind (edgeAt G p₀ t u w i') =
          ∑ u, ∑ w : Fin t → Fin d, ind (edgeAt G p₀ t u w i') * ind (edgeAt G p₀ t u w i) := by
        simp_rw [mul_comm]
      rw [hc]
      linarith
  have hcard : (Ico a (a + K)).card = K := by simp
  have hsum1 : ∑ i ∈ Ico a (a + K), ∑ i' ∈ Ico a (a + K), (if i = i' then (1 : ℝ) else 0) = K := by
    rw [Finset.sum_congr rfl fun i hi => by rw [Finset.sum_ite_eq, ite_eq_left hi]]
    simp [hcard]
  have hsum2 : ∑ _i ∈ Ico a (a + K), ∑ _i' ∈ Ico a (a + K), μ = K * K * μ := by
    simp [hcard]
    ring
  have hsum3 : ∑ i ∈ Ico a (a + K), ∑ i' ∈ Ico a (a + K),
      (if i < i' then ρ ^ (i' - i - 1) else 0) ≤ K * (1 - ρ)⁻¹ :=
    calc _ ≤ ∑ _i ∈ Ico a (a + K), (1 - ρ)⁻¹ :=
          Finset.sum_le_sum fun i _ => geom_window hρ0 hρ1 i a (a + K)
      _ = _ := by simp [hcard]
  have hsum4 : ∑ i ∈ Ico a (a + K), ∑ i' ∈ Ico a (a + K),
      (if i' < i then ρ ^ (i - i' - 1) else 0) ≤ K * (1 - ρ)⁻¹ := by
    rw [Finset.sum_comm]
    exact hsum3
  calc _ ≤ ∑ i ∈ Ico a (a + K), ∑ i' ∈ Ico a (a + K),
        D * ((if i = i' then 1 else 0) + μ + (if i < i' then ρ ^ (i' - i - 1) else 0) +
          (if i' < i then ρ ^ (i - i' - 1) else 0)) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun i' hi' => hbound i hi i' hi'
    _ = D * (∑ i ∈ Ico a (a + K), ∑ i' ∈ Ico a (a + K), (if i = i' then (1 : ℝ) else 0) +
          ∑ _i ∈ Ico a (a + K), ∑ _i' ∈ Ico a (a + K), μ +
          ∑ i ∈ Ico a (a + K), ∑ i' ∈ Ico a (a + K), (if i < i' then ρ ^ (i' - i - 1) else 0) +
          ∑ i ∈ Ico a (a + K), ∑ i' ∈ Ico a (a + K),
            (if i' < i then ρ ^ (i - i' - 1) else 0)) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ D * (K + K * K * μ + K * (1 - ρ)⁻¹ + K * (1 - ρ)⁻¹) := by
        rw [hsum1, hsum2]
        exact mul_le_mul_of_nonneg_left (by linarith) hD0
    _ = _ := by rw [hD]; ring

end Moments

section Assembly

open MathlibExt.Combinatorics.SpectralExpander

variable {V S : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

omit [DecidableEq V] in
private lemma unsat_nonneg [Nonempty S] (G : ConstraintGraph V d S) : 0 ≤ unsat G := by
  unfold unsat minimumViolationFraction
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨a, rfl⟩
  positivity

omit [DecidableEq V] in
private lemma unsat_le (G : ConstraintGraph V d S) (σ : V → S) (F : Finset (V × Fin d))
    (hF : ∀ e, ¬ G.constraint e (σ e.1) (σ (G.graph.rot e).1) → e ∈ F) :
    unsat G ≤ F.card / (Fintype.card V * d) := by
  classical
  unfold unsat minimumViolationFraction
  refine csInf_le_of_le ⟨0, ?_⟩ ⟨σ, rfl⟩ ?_
  · rintro _ ⟨a, rfl⟩
    positivity
  · rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    dsimp only
    gcongr
    exact fun e he => hF e (Finset.mem_filter.mp he).2

omit [DecidableEq V] in
private lemma le_poweredUnsat [Nonempty S] (G : ConstraintGraph V d S) (t : ℕ) (B : ℝ)
    (h : ∀ a : V → PoweredAlphabet d t S, ∀ T : Finset (V × (Fin t → Fin d)),
      (∀ e, ¬ poweredConstraint G t e.1 (walkEnd G t e.1 e.2) (a e.1) (a (walkEnd G t e.1 e.2)) →
        e ∈ T) → B ≤ T.card / (Fintype.card V * (d : ℝ) ^ t)) :
    B ≤ poweredUnsat G t := by
  classical
  unfold poweredUnsat minimumViolationFraction
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨a, rfl⟩
  have := h a _ fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using this

omit [Fintype V] in
/-- A violated constraint of `G` between two agreeing neighbourhoods violates the powered
constraint. -/
private lemma not_poweredConstraint (G : ConstraintGraph V d S) {t : ℕ}
    (a : V → PoweredAlphabet d t S) (σ : V → S) (e : V × Fin d)
    (he : ¬ G.constraint e (σ e.1) (σ (G.graph.rot e).1)) (u v : V)
    (hu : agree G a (σ e.1) e.1 u ≠ 0)
    (hv : agree G a (σ (G.graph.rot e).1) (G.graph.rot e).1 v ≠ 0) :
    ¬ poweredConstraint G t u v (a u) (a v) := by
  have h1 : ∃ w, walkEnd G ((t + 1) / 2) u w = e.1 ∧ a u w = σ e.1 := by
    by_contra hc
    exact hu (by unfold agree; exact ite_eq_right hc)
  have h2 : ∃ w, walkEnd G ((t + 1) / 2) v w = (G.graph.rot e).1 ∧
      a v w = σ (G.graph.rot e).1 := by
    by_contra hc
    exact hv (by unfold agree; exact ite_eq_right hc)
  obtain ⟨w₁, hw₁, ha₁⟩ := h1
  obtain ⟨w₂, hw₂, ha₂⟩ := h2
  rintro ⟨f, hf1, hf2, hf3⟩
  apply he
  have hc := hf3 e ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
  have e1 : f e.1 = σ e.1 := by rw [← ha₁, ← hf1 w₁, hw₁]
  have e2 : f (G.graph.rot e).1 = σ (G.graph.rot e).1 := by rw [← ha₂, ← hf2 w₂, hw₂]
  rwa [e1, e2] at hc

omit [DecidableEq V] in
private lemma cauchy_count {ι : Type*} [Fintype ι] (X Y : ι → ℝ) (hX0 : ∀ e, 0 ≤ X e)
    (hXY : ∀ e, X e ≤ Y e) (T : Finset ι) (hT : ∀ e, X e ≠ 0 → e ∈ T) :
    (∑ e, X e) ^ 2 ≤ T.card * ∑ e, Y e ^ 2 := by
  classical
  have h1 : ∑ e, X e = ∑ e, (if e ∈ T then (1 : ℝ) else 0) * X e := by
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : e ∈ T
    · simp [he]
    · have : X e = 0 := by
        by_contra hc
        exact he (hT e hc)
      simp [he, this]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun e => if e ∈ T then (1 : ℝ) else 0) X
  have h2 : ∑ e, (if e ∈ T then (1 : ℝ) else 0) ^ 2 = T.card := by simp
  have h3 : ∑ e, X e ^ 2 ≤ ∑ e, Y e ^ 2 :=
    Finset.sum_le_sum fun e _ => pow_le_pow_left₀ (hX0 e) (hXY e) 2
  rw [h1]
  calc _ ≤ _ := hcs
    _ = T.card * ∑ e, X e ^ 2 := by rw [h2]
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)

omit [DecidableEq V] in
/-- **Short walks.** Every violated constraint of `G` yields a violated constraint of `G^t`. -/
private lemma small_case [Nonempty V] [Nonempty S] (G : ConstraintGraph V d S)
    (hloop : ∀ v : V, ∃ i : Fin d, (G.graph.rot (v, i)).1 = v) (t : ℕ) (ht : 1 ≤ t)
    (a : V → PoweredAlphabet d t S) (T : Finset (V × (Fin t → Fin d)))
    (hT : ∀ e, ¬ poweredConstraint G t e.1 (walkEnd G t e.1 e.2) (a e.1) (a (walkEnd G t e.1 e.2)) →
      e ∈ T) :
    unsat G / (d : ℝ) ^ (t - 1) ≤ T.card / (Fintype.card V * (d : ℝ) ^ t) := by
  classical
  have hdpos : 0 < d := Fin.pos (hloop (Classical.arbitrary V)).choose
  choose ℓ hℓ using hloop
  have hlw : ∀ k x, walkEnd G k x (fun _ => ℓ x) = x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      change walkEnd G k (G.graph.rot (x, ℓ x)).1 (fun _ => ℓ x) = x
      rw [hℓ x]
      exact ih x
  set σ : V → S := fun x => a x (fun _ => ℓ x) with hσ
  set F : Finset (V × Fin d) :=
    Finset.univ.filter fun e => ¬ G.constraint e (σ e.1) (σ (G.graph.rot e).1) with hFdef
  have hu := unsat_le G σ F fun e he => by simp [F, he]
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have hcard : F.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn
      (fun e => (e.1, Fin.cons e.2 (fun _ => ℓ (G.graph.rot e).1))) (fun e he => ?_) ?_
    · have hv : walkEnd G (t + 1) e.1 (Fin.cons e.2 (fun _ => ℓ (G.graph.rot e).1)) =
          (G.graph.rot e).1 := by
        rw [walkEnd_cons]
        exact hlw t _
      have he' : ¬ G.constraint e (σ e.1) (σ (G.graph.rot e).1) := by
        simpa [F] using he
      apply hT
      simp only
      rw [hv]
      rintro ⟨f, hf1, hf2, hf3⟩
      apply he'
      have hc := hf3 e ⟨fun _ => ℓ e.1, hlw _ _⟩ ⟨fun _ => ℓ (G.graph.rot e).1, hlw _ _⟩
      have e1 := hf1 (fun _ => ℓ e.1)
      have e2 := hf2 (fun _ => ℓ (G.graph.rot e).1)
      rw [hlw] at e1 e2
      rwa [e1, e2] at hc
    · intro e₁ _ e₂ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have h3 := congrFun h2 0
      simp only [Fin.cons_zero] at h3
      exact Prod.ext h1 h3
  have hd : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  calc unsat G / (d : ℝ) ^ (t + 1 - 1) ≤ F.card / (Fintype.card V * d) / (d : ℝ) ^ t := by
        rw [Nat.add_sub_cancel]
        exact div_le_div_of_nonneg_right hu (by positivity)
    _ = F.card / (Fintype.card V * (d : ℝ) ^ (t + 1)) := by
        rw [pow_succ]
        field_simp
    _ ≤ _ := by
        gcongr

end Assembly

section Large

open MathlibExt.Combinatorics.SpectralExpander

variable {V S : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **Long walks.** Plurality decoding, the first and second moments of the number of violated
edges seen in the middle of a walk, and the Cauchy-Schwarz inequality. -/
private lemma large_case [Nonempty V] [Fintype S] [Nonempty S] (G : ConstraintGraph V d S)
    (hd : 1 ≤ d) (hloop : ∀ v : V, ∃ i : Fin d, (G.graph.rot (v, i)).1 = v)
    {lam : ℝ} (hlam : 0 < lam) (hlamd : lam < d) (hspec : IsSpectralBound G.graph.adjMatrix lam)
    (t m : ℕ) (ht : 1 ≤ t) (hm1 : 1 ≤ m) (hmr : m ≤ (t + 1) / 2)
    (hcond : 2 * m * (d : ℝ) * (Fintype.card S * Real.sqrt ((t + 1) / 2 : ℕ) + m) ≤
      ((t + 1) / 2 : ℕ))
    (a : V → PoweredAlphabet d t S) (T : Finset (V × (Fin t → Fin d)))
    (hT : ∀ e, ¬ poweredConstraint G t e.1 (walkEnd G t e.1 e.2) (a e.1) (a (walkEnd G t e.1 e.2)) →
      e ∈ T) :
    ∃ μ : ℝ, unsat G ≤ μ ∧ 0 ≤ μ ∧
      (3 / (8 * (Fintype.card S : ℝ))) ^ 4 * (m * μ) / (1 + 2 * (1 - lam / d)⁻¹ + m * μ) ≤
        T.card / (Fintype.card V * (d : ℝ) ^ t) := by
  classical
  set r := (t + 1) / 2 with hr
  set q : ℝ := (Fintype.card S : ℝ) with hq
  have hq1 : 1 ≤ q := by rw [hq]; exact_mod_cast Fintype.card_pos
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hr1 : 1 ≤ r := by omega
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  obtain ⟨p₀, -⟩ := hloop (Classical.arbitrary V)
  obtain ⟨σ, hσ⟩ := exists_plurality G a
  set F : Finset (V × Fin d) :=
    Finset.univ.filter fun e => ¬ G.constraint e (σ e.1) (σ (G.graph.rot e).1) with hFdef
  have hF : ∀ e, G.graph.rot e ∈ F ↔ e ∈ F := by
    intro e
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, G.graph.rot_rot]
    rw [G.constraint_reverse e]
  set μ : ℝ := (F.card : ℝ) / (Fintype.card V * d) with hμ
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hμ0 : 0 ≤ μ := by positivity
  refine ⟨μ, unsat_le G σ F (fun e he => by simp [F, he]), hμ0, ?_⟩
  -- parameters of the comparison of walk lengths
  set s : ℝ := q * Real.sqrt r with hs_def
  have hsqrt : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by linarith)
  have hs : 0 < s := by positivity
  set ε : ℝ := 1 / (2 * m) with hε_def
  have hε0 : 0 ≤ ε := by positivity
  have hεm : (m : ℝ) * ε ≤ 1 / 2 := by
    have : (m : ℝ) * ε = 1 / 2 := by rw [hε_def]; field_simp
    rw [this]
  have hε1 : ε ≤ 1 := by
    rw [hε_def, div_le_one (by positivity)]
    linarith
  have hε : (d : ℝ) * (s + m) ≤ ε * r := by
    rw [hε_def, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc (d : ℝ) * (s + m) * (2 * m) = 2 * m * d * (q * Real.sqrt r + m) := by rw [hs_def]; ring
      _ ≤ r := hcond
  set p : ℝ := ((d : ℝ) - 1) / d with hp
  have htail : r * p * (1 - p) / s ^ 2 ≤ 1 / (4 * q) := by
    have hs2 : s ^ 2 = q ^ 2 * r := by
      rw [hs_def, mul_pow, Real.sq_sqrt (by positivity)]
    have hpp : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    rw [hs2, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (r : ℝ) * p * (1 - p) ≤ r * (1 / 4) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hpp (by positivity)
    nlinarith
  set c : ℝ := 3 / (8 * q) with hc_def
  have hc0 : 0 ≤ c := by positivity
  have hgood : ∀ i, r ≤ i + m → i ≤ r + m → ∀ x,
      c * (d : ℝ) ^ i ≤ (G.graph.adjMatrix ^ i *ᵥ agree G a (σ x) x) x := by
    intro i hi1 hi2 x
    have h := cmp_vertex G hloop hd (agree G a (σ x) x) (agree_nonneg G a (σ x) x)
      (agree_le_one G a (σ x) x) x hs hε0 hεm hε1 hε hi1 hi2
    have h1 : 1 / q ≤ (G.graph.adjMatrix ^ r *ᵥ agree G a (σ x) x) x / (d : ℝ) ^ r := by
      rw [le_div_iff₀ (pow_pos hd0 r)]
      calc 1 / q * (d : ℝ) ^ r = (d : ℝ) ^ r / q := by ring
        _ ≤ _ := hσ x
    have h3 : c ≤ (G.graph.adjMatrix ^ i *ᵥ agree G a (σ x) x) x / (d : ℝ) ^ i := by
      have e : (1 / 2 : ℝ) * (1 / q - 1 / (4 * q)) = c := by
        rw [hc_def]; field_simp; ring
      rw [← e]
      refine le_trans ?_ h
      rw [← hp]
      gcongr
    rwa [le_div_iff₀ (pow_pos hd0 i)] at h3
  have hat : r - m + m ≤ t := by omega
  have hci : ∀ i ∈ Ico (r - m) (r - m + m), ∀ x,
      c * (d : ℝ) ^ i ≤ (G.graph.adjMatrix ^ i *ᵥ agree G a (σ x) x) x ∧
      c * (d : ℝ) ^ (t - 1 - i) ≤ (G.graph.adjMatrix ^ (t - 1 - i) *ᵥ agree G a (σ x) x) x := by
    intro i hi x
    rw [Finset.mem_Ico] at hi
    exact ⟨hgood i (by omega) (by omega) x, hgood (t - 1 - i) (by omega) (by omega) x⟩
  have fm := first_moment G p₀ F (fun x => agree G a (σ x) x) t (r - m) m hat c hc0 hci
  have sm := second_moment G p₀ hd hlam hlamd hspec F hF t (r - m) m hat
  -- the number of hits and the number of violated edges in the window
  obtain ⟨X, hX⟩ : ∃ X : V × (Fin t → Fin d) → ℝ, ∀ e, X e =
      ∑ i ∈ Ico (r - m) (r - m + m),
        ((if edgeAt G p₀ t e.1 e.2 i ∈ F then (1 : ℝ) else 0) *
          agree G a (σ (edgeAt G p₀ t e.1 e.2 i).1) (edgeAt G p₀ t e.1 e.2 i).1 e.1) *
        agree G a (σ (G.graph.rot (edgeAt G p₀ t e.1 e.2 i)).1)
          (G.graph.rot (edgeAt G p₀ t e.1 e.2 i)).1 (walkEnd G t e.1 e.2) := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : V × (Fin t → Fin d) → ℝ, ∀ e, Y e =
      ∑ i ∈ Ico (r - m) (r - m + m), (if edgeAt G p₀ t e.1 e.2 i ∈ F then (1 : ℝ) else 0) :=
    ⟨_, fun _ => rfl⟩
  have hX0 : ∀ e, 0 ≤ X e := fun e => by
    rw [hX]
    refine Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg ?_ (agree_nonneg ..))
      (agree_nonneg ..)
    split_ifs <;> norm_num
  have hXY : ∀ e, X e ≤ Y e := fun e => by
    rw [hX, hY]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := agree_le_one G a (σ (edgeAt G p₀ t e.1 e.2 i).1) (edgeAt G p₀ t e.1 e.2 i).1 e.1
    have h2 := agree_le_one G a (σ (G.graph.rot (edgeAt G p₀ t e.1 e.2 i)).1)
      (G.graph.rot (edgeAt G p₀ t e.1 e.2 i)).1 (walkEnd G t e.1 e.2)
    have h3 := agree_nonneg G a (σ (edgeAt G p₀ t e.1 e.2 i).1) (edgeAt G p₀ t e.1 e.2 i).1 e.1
    have h4 := agree_nonneg G a (σ (G.graph.rot (edgeAt G p₀ t e.1 e.2 i)).1)
      (G.graph.rot (edgeAt G p₀ t e.1 e.2 i)).1 (walkEnd G t e.1 e.2)
    split_ifs
    · nlinarith
    · simp
  have hTX : ∀ e, X e ≠ 0 → e ∈ T := by
    intro e he
    rw [hX] at he
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    apply hT
    have hFi : edgeAt G p₀ t e.1 e.2 i ∈ F := by
      by_contra hc
      simp [hc] at hi
    have hu : agree G a (σ (edgeAt G p₀ t e.1 e.2 i).1) (edgeAt G p₀ t e.1 e.2 i).1 e.1 ≠ 0 :=
      fun h0 => hi (by simp [h0])
    have hv : agree G a (σ (G.graph.rot (edgeAt G p₀ t e.1 e.2 i)).1)
        (G.graph.rot (edgeAt G p₀ t e.1 e.2 i)).1 (walkEnd G t e.1 e.2) ≠ 0 :=
      fun h0 => hi (by simp [h0])
    exact not_poweredConstraint G a σ _ (by simpa [F] using hFi) e.1 (walkEnd G t e.1 e.2) hu hv
  have hcs := cauchy_count X Y hX0 hXY T hTX
  have hSX : (m : ℝ) * F.card * c ^ 2 * (d : ℝ) ^ (t - 1) ≤ ∑ e, X e := by
    rw [Fintype.sum_prod_type]
    simp only [hX]
    exact fm
  have hSY : ∑ e, Y e ^ 2 ≤ (d : ℝ) ^ (t - 1) * F.card * m * (1 + m * μ + 2 * (1 - lam / d)⁻¹) := by
    rw [Fintype.sum_prod_type]
    simp only [hY]
    exact sm
  have hρ : 0 ≤ (1 - lam / d)⁻¹ := by
    have : lam / d < 1 := (div_lt_one hd0).mpr hlamd
    exact inv_nonneg.mpr (by linarith)
  have hden : 0 < 1 + 2 * (1 - lam / d)⁻¹ + m * μ := by positivity
  by_cases hF0 : F.card = 0
  · have : μ = 0 := by rw [hμ, hF0]; simp
    rw [this]
    simp only [mul_zero, zero_div]
    positivity
  · have hFpos : (0 : ℝ) < F.card := by exact_mod_cast Nat.pos_of_ne_zero hF0
    set P := (d : ℝ) ^ (t - 1) * F.card * m with hP
    have hP0 : 0 < P := by positivity
    have hL : (P * c ^ 2) ^ 2 ≤ T.card * (P * (1 + m * μ + 2 * (1 - lam / d)⁻¹)) := by
      have h1 : P * c ^ 2 ≤ ∑ e, X e := by
        calc P * c ^ 2 = (m : ℝ) * F.card * c ^ 2 * (d : ℝ) ^ (t - 1) := by rw [hP]; ring
          _ ≤ _ := hSX
      calc (P * c ^ 2) ^ 2 ≤ (∑ e, X e) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ ≤ T.card * ∑ e, Y e ^ 2 := hcs
        _ ≤ _ := mul_le_mul_of_nonneg_left hSY (Nat.cast_nonneg _)
    have hkey : P * c ^ 4 ≤ T.card * (1 + m * μ + 2 * (1 - lam / d)⁻¹) := by
      have h2 : P * (P * c ^ 4) ≤ P * (T.card * (1 + m * μ + 2 * (1 - lam / d)⁻¹)) := by
        calc P * (P * c ^ 4) = (P * c ^ 2) ^ 2 := by ring
          _ ≤ _ := hL
          _ = _ := by ring
      exact le_of_mul_le_mul_left h2 hP0
    have hmμ : (m : ℝ) * μ * (Fintype.card V * (d : ℝ) ^ t) = P := by
      have hdt : (d : ℝ) ^ t = (d : ℝ) ^ (t - 1) * d := by
        rw [← pow_succ]
        congr 1
        omega
      rw [hμ, hP, hdt]
      field_simp
    rw [div_le_div_iff₀ hden (by positivity)]
    calc (3 / (8 * q)) ^ 4 * (m * μ) * (Fintype.card V * (d : ℝ) ^ t) = P * c ^ 4 := by
          rw [← hmμ, hc_def]
          ring
      _ ≤ _ := hkey
      _ = _ := by ring

end Large

private lemma final_real {β c4 C K t u μ M Y : ℝ} (hc : 0 ≤ c4) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hKt : K ≤ t) (hM : 0 < M) (hsq : Real.sqrt t < 4 * M * K)
    (hβ : β ≤ c4 / (8 * M * C)) (hu0 : 0 ≤ u) (hu : u ≤ μ)
    (hY : c4 * (K * μ) / (C + K * μ) ≤ Y) : β * Real.sqrt t * min u (1 / t) ≤ Y := by
  have ht : 0 < t := by linarith
  have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hμ0 : 0 ≤ μ := le_trans hu0 hu
  set y := K * u with hy
  have hy0 : 0 ≤ y := by positivity
  have hyμ : y ≤ K * μ := mul_le_mul_of_nonneg_left hu (by linarith)
  have hmin : Real.sqrt t * min u (1 / t) ≤ 8 * M * (y / (1 + y)) := by
    rcases le_total u (1 / t) with h | h
    · rw [min_eq_left h]
      have hy1 : y ≤ 1 := by
        calc y ≤ K * (1 / t) := mul_le_mul_of_nonneg_left h (by linarith)
          _ = K / t := by ring
          _ ≤ 1 := by rw [div_le_one ht]; exact hKt
      have h2 : y / 2 ≤ y / (1 + y) := div_le_div_of_nonneg_left hy0 (by linarith) (by linarith)
      have h3 : Real.sqrt t * u ≤ 4 * M * K * u := mul_le_mul_of_nonneg_right hsq.le hu0
      nlinarith
    · rw [min_eq_right h]
      have hy1 : K / t ≤ y := by
        calc K / t = K * (1 / t) := by ring
          _ ≤ K * u := mul_le_mul_of_nonneg_left h (by linarith)
      have hKt1 : K / t ≤ 1 := by rw [div_le_one ht]; exact hKt
      have hKt0 : 0 < K / t := by positivity
      have h2 : (K / t) / 2 ≤ y / (1 + y) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        nlinarith
      have h3 : Real.sqrt t * (1 / t) ≤ 4 * M * K * (1 / t) :=
        mul_le_mul_of_nonneg_right hsq.le (by positivity)
      have h4 : 4 * M * K * (1 / t) = 8 * M * ((K / t) / 2) := by ring
      nlinarith
  have h5 : c4 * y / (C * (1 + y)) ≤ c4 * (K * μ) / (C + K * μ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h6 : y * (C + K * μ) ≤ K * μ * (C * (1 + y)) := by
      nlinarith [mul_le_mul_of_nonneg_right hyμ (by linarith : (0 : ℝ) ≤ C),
        mul_nonneg (mul_nonneg hy0 (mul_nonneg (by linarith : (0 : ℝ) ≤ K) hμ0))
          (by linarith : (0 : ℝ) ≤ C - 1)]
    nlinarith [mul_le_mul_of_nonneg_left h6 hc]
  calc β * Real.sqrt t * min u (1 / t) = β * (Real.sqrt t * min u (1 / t)) := by ring
    _ ≤ c4 / (8 * M * C) * (8 * M * (y / (1 + y))) := by
        apply mul_le_mul hβ hmin
        · exact mul_nonneg hst (le_min hu0 (by positivity))
        · positivity
    _ = c4 * y / (C * (1 + y)) := by field_simp
    _ ≤ _ := h5
    _ ≤ Y := hY
/-- **Dinur's graph-powering amplification lemma.** For fixed degree `d`, alphabet size `q`, and
unnormalized adjacency spectral bound `0 < lam < d`, a positive constant `β₂`, depending only on
these parameters, satisfies
`UNSAT(G^t) ≥ β₂ * sqrt(t) * min(UNSAT(G), 1/t)` for every positive integer `t` and every
`d`-regular constraint graph with a self-loop at each vertex and spectral bound at most `lam`.

Vertex and alphabet types are finite and nonempty, making the least violation fractions genuine
minima. Edges and walks use the reversible port convention of `RotationMap`: each outgoing port
contributes once to adjacency and to the uniform constraint measure. Powered labels have exactly
`d ^ ⌈t/2⌉` coordinates, indexed by walks; satisfying constraints requires that coordinates
reaching the same vertex agree, and the powered constraint checks the constraints of `G` between
the two neighborhoods. The spectral hypothesis acts on the orthogonal complement of the
constants, with no normalization by `d`.

Source: I. Dinur, "The PCP theorem by gap amplification", Journal of the ACM 54(3), 2007,
Section 1.2 (definition of graph powering) and Lemma 1.6; Proposition 2.5 there supplies the
random-walk estimate used in the proof. Preprint: ECCC TR05-046,
https://eccc.weizmann.ac.il/report/2005/046/ -/
public theorem dinur_graph_powering (d q : ℕ) (lam : ℝ) (hlam : 0 < lam) (hlamd : lam < d) :
    ∃ β₂ : ℝ, 0 < β₂ ∧
      ∀ (t : ℕ), 1 ≤ t →
        ∀ (V S : Type) [Fintype V] [Nonempty V] [DecidableEq V]
          [Fintype S] [Nonempty S],
          Fintype.card S = q →
          ∀ G : ConstraintGraph V d S,
            (∀ v : V, ∃ i : Fin d, (G.graph.rot (v, i)).1 = v) →
            MathlibExt.Combinatorics.SpectralExpander.IsSpectralBound G.graph.adjMatrix lam →
            β₂ * Real.sqrt (t : ℝ) * min (unsat G) (1 / (t : ℝ)) ≤ poweredUnsat G t
    := by
  have hd : 1 ≤ d := by
    have h0 : (0 : ℝ) < d := lt_trans hlam hlamd
    have : 0 < d := by exact_mod_cast h0
    omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hρ1 : lam / d < 1 := (div_lt_one (by linarith)).mpr hlamd
  set q' : ℕ := max q 1 with hq'_def
  have hq'1 : 1 ≤ q' := le_max_right _ _
  set M : ℕ := 4 * d * q' with hM_def
  have hM : 0 < M := by positivity
  set T₀ : ℕ := 2 * M ^ 2 with hT₀
  set C : ℝ := 1 + 2 * (1 - lam / d)⁻¹ with hC_def
  have hC : 1 ≤ C := by
    have : 0 ≤ (1 - lam / d)⁻¹ := inv_nonneg.mpr (by linarith)
    linarith
  set c4 : ℝ := (3 / (8 * (q' : ℝ))) ^ 4 with hc4
  set βs : ℝ := 1 / (T₀ * (d : ℝ) ^ T₀) with hβs
  set βl : ℝ := c4 / (8 * M * C) with hβl
  have hβs0 : 0 < βs := by positivity
  have hβl0 : 0 < βl := by positivity
  refine ⟨min βs βl, lt_min hβs0 hβl0, ?_⟩
  intro t ht V S _ _ _ _ _ hqS G hloop hspec
  apply le_poweredUnsat G t
  intro a T hT
  have hq' : (Fintype.card S : ℝ) = q' := by
    have : 1 ≤ q := hqS ▸ Fintype.card_pos
    rw [hqS, hq'_def, max_eq_left this]
  have hu0 := unsat_nonneg G
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  rcases lt_or_ge t T₀ with htT | htT
  · -- short walks
    have hs := small_case G hloop t ht a T hT
    refine le_trans ?_ hs
    have hsqt : Real.sqrt t ≤ t := by
      have h1 : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr htR
      calc Real.sqrt t ≤ Real.sqrt t * Real.sqrt t := le_mul_of_one_le_right (by positivity) h1
        _ = t := Real.mul_self_sqrt (by positivity)
    have hβt : βs * t ≤ 1 / (d : ℝ) ^ (t - 1) := by
      have hT0 : (0 : ℝ) < T₀ := by positivity
      calc βs * t ≤ βs * T₀ := mul_le_mul_of_nonneg_left (by exact_mod_cast htT.le) hβs0.le
        _ = 1 / (d : ℝ) ^ T₀ := by rw [hβs]; field_simp
        _ ≤ 1 / (d : ℝ) ^ (t - 1) :=
            one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hdR (by omega))
    have e1 : min βs βl * Real.sqrt t ≤ βs * t :=
      mul_le_mul (min_le_left _ _) hsqt (Real.sqrt_nonneg _) hβs0.le
    have e2 : 0 ≤ min (unsat G) (1 / (t : ℝ)) := le_min hu0 (by positivity)
    calc min βs βl * Real.sqrt t * min (unsat G) (1 / (t : ℝ))
        ≤ βs * t * min (unsat G) (1 / (t : ℝ)) := mul_le_mul_of_nonneg_right e1 e2
      _ ≤ βs * t * unsat G := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ 1 / (d : ℝ) ^ (t - 1) * unsat G := mul_le_mul_of_nonneg_right hβt hu0
      _ = unsat G / (d : ℝ) ^ (t - 1) := by ring
  · -- long walks
    obtain ⟨r, hr⟩ : ∃ r, r = (t + 1) / 2 := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, m = Nat.sqrt r / M := ⟨_, rfl⟩
    have hMr : M * M ≤ r := by
      rw [hr, Nat.le_div_iff_mul_le (by norm_num)]
      have : T₀ = 2 * (M * M) := by rw [hT₀]; ring
      omega
    have hsr : M ≤ Nat.sqrt r := Nat.le_sqrt.mpr hMr
    have hm1 : 1 ≤ m := by
      rw [hm, Nat.le_div_iff_mul_le hM]
      omega
    have hmr : m ≤ r := hm ▸ (Nat.div_le_self _ _).trans (Nat.sqrt_le_self r)
    have hmM : (m : ℝ) * M ≤ Real.sqrt r := by
      have h1 : m * M ≤ Nat.sqrt r := hm ▸ Nat.div_mul_le_self _ _
      calc (m : ℝ) * M ≤ Nat.sqrt r := by exact_mod_cast h1
        _ ≤ Real.sqrt r := Real.nat_sqrt_le_real_sqrt
    have hcond : 2 * m * (d : ℝ) * (Fintype.card S * Real.sqrt r + m) ≤ r := by
      rw [hq']
      set x := Real.sqrt r with hx
      have hx0 : 0 ≤ x := Real.sqrt_nonneg _
      have hx2 : x ^ 2 = r := Real.sq_sqrt (by positivity)
      have hMR : (M : ℝ) = 4 * d * q' := by rw [hM_def]; push_cast; ring
      rw [hMR] at hmM
      have hq'R : (1 : ℝ) ≤ q' := by exact_mod_cast hq'1
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have h1 : 2 * m * (d : ℝ) * q' * x ≤ x ^ 2 / 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hmM hx0]
      have h2 : 2 * (d : ℝ) * m ^ 2 ≤ x ^ 2 / 8 := by
        have h3 : ((m : ℝ) * (4 * d * q')) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hmM 2
        have hq2 : (1 : ℝ) ≤ (q' : ℝ) ^ 2 := by nlinarith
        have h4 : (d : ℝ) ≤ (d : ℝ) ^ 2 * (q' : ℝ) ^ 2 :=
          calc (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
            _ = (d : ℝ) ^ 2 * 1 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hq2 (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg (m : ℝ))]
      nlinarith
    have hsq : Real.sqrt t < 4 * M * m := by
      have hdiv : Nat.sqrt r < M * (m + 1) := hm ▸ Nat.lt_mul_div_succ _ hM
      have hsr' : r < (Nat.sqrt r + 1) ^ 2 := Nat.lt_succ_sqrt' r
      have h1 : Nat.sqrt r + 1 ≤ 2 * M * m := by
        have e1 : M ≤ M * m := Nat.le_mul_of_pos_right M hm1
        have e2 : M * (m + 1) = M * m + M := by ring
        have e3 : 2 * M * m = M * m + M * m := by ring
        linarith
      have h2 : r < (2 * M * m) ^ 2 := lt_of_lt_of_le hsr' (Nat.pow_le_pow_left h1 2)
      have ht2 : t ≤ 2 * r := by omega
      have e4 : (4 * M * m) ^ 2 = 4 * (2 * M * m) ^ 2 := by ring
      have h3 : t < (4 * M * m) ^ 2 := by linarith
      rw [Real.sqrt_lt' (by positivity)]
      exact_mod_cast h3
    have hKt : (m : ℝ) ≤ t := by exact_mod_cast (show m ≤ t by omega)
    rw [hr] at hmr hcond
    obtain ⟨μ, huμ, -, hY⟩ :=
      large_case G hd hloop hlam hlamd hspec t m ht hm1 hmr hcond a T hT
    rw [hq'] at hY
    exact final_real (by positivity) hC (by exact_mod_cast hm1) hKt (by exact_mod_cast hM) hsq
      (min_le_right _ _) hu0 huμ hY

end DinurGraphPowering
