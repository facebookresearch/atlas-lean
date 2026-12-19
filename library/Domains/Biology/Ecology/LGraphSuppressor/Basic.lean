/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.BirthDeathMoranLumping
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# ℓ-graphs and the lumped absorption equations on them

The ℓ-graph `ℓ_{2n+2}` (`lGraph n`) has the vertices `(i, k)`, for `i ∈ {0, 1}` and `k < n`, which
form a complete graph `K_{2n}` split into the halves `H_0` and `H_1`, and two further vertices `u_0`
and `u_1`, with `u_i` joined to every vertex of `H_i` and to the other of the two. Alcalde Cuesta,
González Sequeiros and Lozano Rojo introduce these graphs, for `n ≥ 2`, as suppressors of selection.
This module reduces the fixation probability of the birth-death Moran process on `ℓ_{2n+2}`, with
mutant fitness `r` and resident fitness `1` and a single mutant placed at a uniformly random vertex,
to a certificate: a solution of the absorption equations lumped along the symmetries of the graph.

## Main definitions

* `lGraph n`: the ℓ-graph `ℓ_{2n+2}`.

## Implementation notes

A mutant set is lumped to its class counts `(k₀, b₀, k₁, b₁)`: the numbers of mutants in `H_0`, at
`u_0`, in `H_1` and at `u_1` (`lGraphState`). The classes are `inl i` for `H_i` and `inr i` for
`u_i` (`lGraphClass`); distinct vertices are adjacent exactly when their classes are related by
`lGraphClassAdj`, the classes have `n` and `1` vertices (`lGraphClassSize`), and the vertices of
`H_i` and `u_i` have degrees `2n` and `n + 1` (`lGraphClassDegree`), so the lumping of
`Domains.Biology.Ecology.BirthDeathMoranLumping` applies. `lumpedCut_lGraphState` writes the lumped
equation at a state out over the twelve ordered pairs of adjacent classes. Exchanging the two halves
together with `u_0` and `u_1` (`lGraphClassSwap`) is a symmetry of the lumped equations
(`lumpedCut_lGraph_swap`), so a certificate `Q` is needed only at the states with
`(k₀, b₀) ≤ (k₁, b₁)` lexicographically; `lGraphSym Q` extends it to all states symmetrically, and
`lGraphPsi Q` reads it on class counts. If `Q` vanishes at the empty state, equals `D ≠ 0` at the
full state and solves the lumped equations at the other states with `(k₀, b₀) ≤ (k₁, b₁)`, then the
fixation probability from a mutant set is `lGraphSym Q` at its class counts divided by `D`, and
averaging over the singletons gives the fixation probability of a single mutant at a uniformly
random vertex, `(2n Q(0,0,1,0) + 2 Q(0,0,0,1)) / ((2n + 2) D)`
(`fixationProb_lGraph_eq_of_certificate`).

The certificates for `ℓ_6`, `ℓ_8` and `ℓ_10` were computed outside Lean, by a program that is not
part of the repository and that anyone can rewrite from this description:
1. Take as unknowns the fixation probabilities `ψ(k₀, b₀, k₁, b₁)` from the states with `k₀, k₁ ≤ n`
   and `b₀, b₁ ≤ 1` other than the empty state `(0, 0, 0, 0)`, where `ψ = 0`, and the full state
   `(n, 1, n, 1)`, where `ψ = 1`.
2. At each such state write the lumped equation of `lumpedCut_lGraphState`, multiplied by
   `2n (n + 1)` so that its coefficients are integer polynomials of degree at most `1` in `r`. This
   is a linear system over `ℤ[r]` with `4 (n + 1)² - 2` unknowns: `34`, `62` and `98` for
   `n = 2, 3, 4`.
3. Solve it exactly over `ℤ[r]` by fraction-free elimination (here `sympy`'s
   `DomainMatrix.solve_den`), which gives `ψ = P / D` with integer polynomials `P` and a common
   denominator `D`; divide out the greatest common divisor of `D` and all the `P`, and the content,
   so that `D` has positive coefficients.
4. Keep `P` at the states with `(k₀, b₀) ≤ (k₁, b₁)`, and `D` at the full state: `20`, `35` and `54`
   numerators of degree at most `17`, `31` and `49`.
5. For the comparison with the well-mixed population, divide `-(X (r^N - 1) - N D r^(N-1) (r - 1))`,
   where `X = 2n P(0,0,1,0) + 2 P(0,0,0,1)` and `N = 2n + 2`, by `(r - 1)²` and by the largest power
   `rᵏ` of `r` that divides it; the quotient `G` has positive coefficients.
Lean then checks each lumped equation and the identity of step 5 with `ring`, independently of how
the polynomials were found. For `ℓ_6` the fixation probability given by the certificate, with its
numerator and denominator made monic, is exactly the `Φ′ / Φ″` that the source gives in its S1 Text
(Supporting Information, "Fixations functions for ℓ6, ℓ8 and ℓ10").

`lGraphClass`, `lGraphClassAdj`, `lGraphClassSize`, `lGraphClassDegree`, `lGraphClassSwap`,
`lGraphState`, `lGraphSym` and `lGraphPsi` are undocumented parts of the statements. Supporting
public lemmas: `lGraphClassAdj_comm`, `lGraph_adj_iff`, `classCount_univ_lGraph`,
`lGraphClassDegree_eq`, `connected_lGraph`, `lGraphSym_swap`, `lumpedCut_lGraphState`,
`lumpedCut_lGraph_swap` and `fixationProb_lGraph_eq_of_certificate`.

## References

* F. Alcalde Cuesta, P. González Sequeiros and Á. Lozano Rojo, *Suppressors of selection*, PLoS ONE
  12(7) (2017) e0180549, Results (Fig 2) and Methods, Eqs. (4)–(7), and S1 Text,
  <https://doi.org/10.1371/journal.pone.0180549>.
-/

@[expose] public section

open Finset Domains.Biology.Ecology.BirthDeathMoranLumping

namespace Domains.Biology.Ecology.LGraphSuppressor

-- The class of a vertex: `inl i` for the half `H_i`, `inr i` for the vertex `u_i`.
def lGraphClass (n : ℕ) : Fin 2 × Fin n ⊕ Fin 2 → Fin 2 ⊕ Fin 2 := Sum.map Prod.fst id

-- Adjacency of distinct vertices in terms of their classes.
def lGraphClassAdj : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → Prop
  | .inl _, .inl _ => True
  | .inl i, .inr j => i = j
  | .inr j, .inl i => i = j
  | .inr _, .inr _ => True

instance : DecidableRel lGraphClassAdj := fun c c' => by
  rcases c with i | i <;> rcases c' with j | j <;> simp only [lGraphClassAdj] <;> infer_instance

theorem lGraphClassAdj_comm (c c' : Fin 2 ⊕ Fin 2) : lGraphClassAdj c c' ↔ lGraphClassAdj c' c := by
  rcases c with i | i <;> rcases c' with j | j <;> simp [lGraphClassAdj, eq_comm]

/-- **ℓ-graph.** The graph $\ell_{2n+2}$ on the vertices $(i, k)$, $i \in \{0, 1\}$, $k < n$,
and two further vertices $u_0$ and $u_1$ (`Sum.inr 0` and `Sum.inr 1`): the vertices $(i, k)$
form a complete graph $K_{2n}$ with the halves $H_0$ ($i = 0$) and $H_1$ ($i = 1$), each $u_i$ is
joined to every vertex of $H_i$, and $u_0$ is joined to $u_1$.

Source: introduced here, for the ℓ-graphs of F. Alcalde Cuesta, P. González Sequeiros and
Á. Lozano Rojo (PLoS ONE 12(7) (2017) e0180549, Results, Fig 2), which are defined there for
$n \ge 2$. -/
def lGraph (n : ℕ) : SimpleGraph (Fin 2 × Fin n ⊕ Fin 2) where
  Adj x y := x ≠ y ∧ lGraphClassAdj (lGraphClass n x) (lGraphClass n y)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, (lGraphClassAdj_comm _ _).1 h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) : DecidableRel (lGraph n).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ _))

theorem lGraph_adj_iff (n : ℕ) {x y : Fin 2 × Fin n ⊕ Fin 2} (hxy : x ≠ y) :
    (lGraph n).Adj x y ↔ lGraphClassAdj (lGraphClass n x) (lGraphClass n y) :=
  ⟨fun h => h.2, fun h => ⟨hxy, h⟩⟩

-- The number of vertices in each class: `n` in a half, `1` for `u_i`.
def lGraphClassSize (n : ℕ) : Fin 2 ⊕ Fin 2 → ℕ := Sum.elim (fun _ => n) (fun _ => 1)

-- The degree of the vertices of each class: `2n` in a half, `n + 1` for `u_i`.
def lGraphClassDegree (n : ℕ) : Fin 2 ⊕ Fin 2 → ℕ := Sum.elim (fun _ => 2 * n) (fun _ => n + 1)

theorem classCount_univ_lGraph (n : ℕ) :
    classCount (lGraphClass n) univ = lGraphClassSize n := by
  have hfst : ∀ i : Fin 2, #{x : Fin 2 × Fin n | x.1 = i} = n := fun i => by
    rw [card_filter, Fintype.sum_prod_type]
    fin_cases i <;> simp [Fin.sum_univ_two]
  funext c
  rcases c with i | i <;> fin_cases i <;> simp only [classCount] <;> rw [card_filter] <;>
    simp [lGraphClass, lGraphClassSize, Fintype.sum_sum_type, hfst]

theorem lGraphClassDegree_eq {n : ℕ} (hn : 1 ≤ n) (c : Fin 2 ⊕ Fin 2) :
    lGraphClassDegree n c = ∑ c', if lGraphClassAdj c c' then
      classCount (lGraphClass n) univ c' - (if c = c' then 1 else 0) else 0 := by
  rw [classCount_univ_lGraph]
  rcases c with i | i <;> fin_cases i <;>
    simp [lGraphClassAdj, lGraphClassSize, lGraphClassDegree, Fintype.sum_sum_type,
      Fin.sum_univ_two] <;> omega

theorem connected_lGraph {n : ℕ} (hn : 1 ≤ n) : (lGraph n).Connected := by
  have hadj : ∀ x y, x ≠ y → lGraphClassAdj (lGraphClass n x) (lGraphClass n y) →
      (lGraph n).Reachable x y := fun x y hxy h => SimpleGraph.Adj.reachable ⟨hxy, h⟩
  have h0 : ∀ y, (lGraph n).Reachable (.inr 0) y := by
    rintro (⟨i, k⟩ | i)
    · fin_cases i
      · exact hadj _ _ (by simp) (by simp [lGraphClass, lGraphClassAdj])
      · exact (hadj (.inr 0) (.inl (0, ⟨0, hn⟩)) (by simp)
          (by simp [lGraphClass, lGraphClassAdj])).trans
          (hadj _ _ (by simp) (by simp [lGraphClass, lGraphClassAdj]))
    · fin_cases i
      · rfl
      · exact hadj _ _ (by simp) (by simp [lGraphClass, lGraphClassAdj])
  have : Nonempty (Fin 2 × Fin n ⊕ Fin 2) := ⟨.inr 0⟩
  exact ⟨fun x y => (h0 x).symm.trans (h0 y)⟩

-- The class counts `(k₀, b₀, k₁, b₁)` as a function on the classes.
def lGraphState (k₀ b₀ k₁ b₁ : ℕ) : Fin 2 ⊕ Fin 2 → ℕ := Sum.elim ![k₀, k₁] ![b₀, b₁]

-- The symmetric extension of a certificate given at the states with `(k₀, b₀) ≤ (k₁, b₁)`.
def lGraphSym (Q : ℕ → ℕ → ℕ → ℕ → ℝ) (k₀ b₀ k₁ b₁ : ℕ) : ℝ :=
  if k₀ < k₁ ∨ (k₀ = k₁ ∧ b₀ ≤ b₁) then Q k₀ b₀ k₁ b₁ else Q k₁ b₁ k₀ b₀

-- A certificate read on class counts.
def lGraphPsi (Q : ℕ → ℕ → ℕ → ℕ → ℝ) (m : Fin 2 ⊕ Fin 2 → ℕ) : ℝ :=
  lGraphSym Q (m (.inl 0)) (m (.inr 0)) (m (.inl 1)) (m (.inr 1))

theorem lGraphSym_swap (Q : ℕ → ℕ → ℕ → ℕ → ℝ) (k₀ b₀ k₁ b₁ : ℕ) :
    lGraphSym Q k₀ b₀ k₁ b₁ = lGraphSym Q k₁ b₁ k₀ b₀ := by
  unfold lGraphSym
  split_ifs with h₁ h₂ h₂
  · obtain rfl : k₀ = k₁ := by omega
    obtain rfl : b₀ = b₁ := by omega
    rfl
  · rfl
  · rfl
  · omega

-- The lumped equation at a state `(k₀, b₀, k₁, b₁)`, written out over the twelve pairs of
-- adjacent classes.
theorem lumpedCut_lGraphState (n : ℕ) (r : ℝ) (Q : ℕ → ℕ → ℕ → ℕ → ℝ) (k₀ b₀ k₁ b₁ : ℕ) :
    lumpedCut lGraphClassAdj (lGraphClassSize n) (lGraphClassDegree n) (fun _ => r) (fun _ => 1)
        (lGraphPsi Q) (lGraphState k₀ b₀ k₁ b₁) =
      ↑k₀ * (↑n - ↑k₀) *
        (r / (2 * ↑n) * (lGraphSym Q (k₀ + 1) b₀ k₁ b₁ - lGraphSym Q k₀ b₀ k₁ b₁) +
          1 / (2 * ↑n) * (lGraphSym Q (k₀ - 1) b₀ k₁ b₁ - lGraphSym Q k₀ b₀ k₁ b₁)) +
      ↑k₀ * (↑n - ↑k₁) *
        (r / (2 * ↑n) * (lGraphSym Q k₀ b₀ (k₁ + 1) b₁ - lGraphSym Q k₀ b₀ k₁ b₁) +
          1 / (2 * ↑n) * (lGraphSym Q (k₀ - 1) b₀ k₁ b₁ - lGraphSym Q k₀ b₀ k₁ b₁)) +
      ↑k₀ * (1 - ↑b₀) *
        (r / (2 * ↑n) * (lGraphSym Q k₀ (b₀ + 1) k₁ b₁ - lGraphSym Q k₀ b₀ k₁ b₁) +
          1 / (↑n + 1) * (lGraphSym Q (k₀ - 1) b₀ k₁ b₁ - lGraphSym Q k₀ b₀ k₁ b₁)) +
      ↑k₁ * (↑n - ↑k₀) *
        (r / (2 * ↑n) * (lGraphSym Q (k₀ + 1) b₀ k₁ b₁ - lGraphSym Q k₀ b₀ k₁ b₁) +
          1 / (2 * ↑n) * (lGraphSym Q k₀ b₀ (k₁ - 1) b₁ - lGraphSym Q k₀ b₀ k₁ b₁)) +
      ↑k₁ * (↑n - ↑k₁) *
        (r / (2 * ↑n) * (lGraphSym Q k₀ b₀ (k₁ + 1) b₁ - lGraphSym Q k₀ b₀ k₁ b₁) +
          1 / (2 * ↑n) * (lGraphSym Q k₀ b₀ (k₁ - 1) b₁ - lGraphSym Q k₀ b₀ k₁ b₁)) +
      ↑k₁ * (1 - ↑b₁) *
        (r / (2 * ↑n) * (lGraphSym Q k₀ b₀ k₁ (b₁ + 1) - lGraphSym Q k₀ b₀ k₁ b₁) +
          1 / (↑n + 1) * (lGraphSym Q k₀ b₀ (k₁ - 1) b₁ - lGraphSym Q k₀ b₀ k₁ b₁)) +
      ↑b₀ * (↑n - ↑k₀) *
        (r / (↑n + 1) * (lGraphSym Q (k₀ + 1) b₀ k₁ b₁ - lGraphSym Q k₀ b₀ k₁ b₁) +
          1 / (2 * ↑n) * (lGraphSym Q k₀ (b₀ - 1) k₁ b₁ - lGraphSym Q k₀ b₀ k₁ b₁)) +
      ↑b₀ * (1 - ↑b₀) *
        (r / (↑n + 1) * (lGraphSym Q k₀ (b₀ + 1) k₁ b₁ - lGraphSym Q k₀ b₀ k₁ b₁) +
          1 / (↑n + 1) * (lGraphSym Q k₀ (b₀ - 1) k₁ b₁ - lGraphSym Q k₀ b₀ k₁ b₁)) +
      ↑b₀ * (1 - ↑b₁) *
        (r / (↑n + 1) * (lGraphSym Q k₀ b₀ k₁ (b₁ + 1) - lGraphSym Q k₀ b₀ k₁ b₁) +
          1 / (↑n + 1) * (lGraphSym Q k₀ (b₀ - 1) k₁ b₁ - lGraphSym Q k₀ b₀ k₁ b₁)) +
      ↑b₁ * (↑n - ↑k₁) *
        (r / (↑n + 1) * (lGraphSym Q k₀ b₀ (k₁ + 1) b₁ - lGraphSym Q k₀ b₀ k₁ b₁) +
          1 / (2 * ↑n) * (lGraphSym Q k₀ b₀ k₁ (b₁ - 1) - lGraphSym Q k₀ b₀ k₁ b₁)) +
      ↑b₁ * (1 - ↑b₀) *
        (r / (↑n + 1) * (lGraphSym Q k₀ (b₀ + 1) k₁ b₁ - lGraphSym Q k₀ b₀ k₁ b₁) +
          1 / (↑n + 1) * (lGraphSym Q k₀ b₀ k₁ (b₁ - 1) - lGraphSym Q k₀ b₀ k₁ b₁)) +
      ↑b₁ * (1 - ↑b₁) *
        (r / (↑n + 1) * (lGraphSym Q k₀ b₀ k₁ (b₁ + 1) - lGraphSym Q k₀ b₀ k₁ b₁) +
          1 / (↑n + 1) * (lGraphSym Q k₀ b₀ k₁ (b₁ - 1) - lGraphSym Q k₀ b₀ k₁ b₁)) := by
  simp (config := { decide := true }) only [lumpedCut, Fintype.sum_sum_type, Fin.sum_univ_two,
    lGraphClassAdj, lGraphClassSize, lGraphClassDegree, lGraphState, lGraphPsi, Sum.elim_inl,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.sub_apply,
    Pi.single_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Fin.isValue, ↓reduceIte,
    add_zero, Nat.sub_zero, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

-- Exchanging the two halves together with `u_0` and `u_1`.
def lGraphClassSwap : (Fin 2 ⊕ Fin 2) ≃ (Fin 2 ⊕ Fin 2) :=
  Equiv.sumCongr (Equiv.swap 0 1) (Equiv.swap 0 1)

theorem lumpedCut_lGraph_swap (n : ℕ) (r : ℝ) (Q : ℕ → ℕ → ℕ → ℕ → ℝ) (k₀ b₀ k₁ b₁ : ℕ) :
    lumpedCut lGraphClassAdj (lGraphClassSize n) (lGraphClassDegree n) (fun _ => r)
        (fun _ => 1) (lGraphPsi Q) (lGraphState k₀ b₀ k₁ b₁) =
      lumpedCut lGraphClassAdj (lGraphClassSize n) (lGraphClassDegree n) (fun _ => r)
        (fun _ => 1) (lGraphPsi Q) (lGraphState k₁ b₁ k₀ b₀) := by
  have hstate : lGraphState k₀ b₀ k₁ b₁ = lGraphState k₁ b₁ k₀ b₀ ∘ lGraphClassSwap := by
    funext c
    rcases c with i | i <;> fin_cases i <;> rfl
  rw [hstate]
  refine lumpedCut_comp_equiv lGraphClassSwap ?_ ?_ ?_ (fun _ => rfl) (fun _ => rfl) ?_ _
  · rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> decide
  · rintro (i | i) <;> rfl
  · rintro (i | i) <;> rfl
  · intro m
    simp only [lGraphPsi, Function.comp_apply]
    exact lGraphSym_swap Q _ _ _ _

-- Class counts as a state `(k₀, b₀, k₁, b₁)`.
private theorem eq_lGraphState (m : Fin 2 ⊕ Fin 2 → ℕ) :
    m = lGraphState (m (.inl 0)) (m (.inr 0)) (m (.inl 1)) (m (.inr 1)) := by
  funext c
  rcases c with i | i <;> fin_cases i <;> rfl

-- The fixation probability of a single mutant at a uniformly random vertex of `ℓ_{2n+2}`, from a
-- certificate `Q` of the lumped equations at the states with `(k₀, b₀) ≤ (k₁, b₁)`.
theorem fixationProb_lGraph_eq_of_certificate {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    {Q : ℕ → ℕ → ℕ → ℕ → ℝ} {D : ℝ} (hD : D ≠ 0) (h0 : Q 0 0 0 0 = 0) (h1 : Q n 1 n 1 = D)
    (hcut : ∀ k₀ ≤ n, ∀ b₀ ≤ 1, ∀ k₁ ≤ n, ∀ b₁ ≤ 1, k₀ < k₁ ∨ (k₀ = k₁ ∧ b₀ ≤ b₁) →
      ¬(k₀ = 0 ∧ b₀ = 0 ∧ k₁ = 0 ∧ b₁ = 0) → ¬(k₀ = n ∧ b₀ = 1 ∧ k₁ = n ∧ b₁ = 1) →
      lumpedCut lGraphClassAdj (lGraphClassSize n) (lGraphClassDegree n) (fun _ => r)
        (fun _ => 1) (lGraphPsi Q) (lGraphState k₀ b₀ k₁ b₁) = 0) :
    BirthDeathMoran.fixationProb (lGraph n) (fun _ => r) (fun _ => 1) =
      (2 * n * Q 0 0 1 0 + 2 * Q 0 0 0 1) / ((2 * n + 2) * D) := by
  let ψ : (Fin 2 ⊕ Fin 2 → ℕ) → ℝ := fun m => D⁻¹ * lGraphPsi Q m
  -- the lumped equations at every state, from the canonical ones by the swap symmetry
  have hcut' : ∀ k₀ ≤ n, ∀ b₀ ≤ 1, ∀ k₁ ≤ n, ∀ b₁ ≤ 1,
      ¬(k₀ = 0 ∧ b₀ = 0 ∧ k₁ = 0 ∧ b₁ = 0) → ¬(k₀ = n ∧ b₀ = 1 ∧ k₁ = n ∧ b₁ = 1) →
      lumpedCut lGraphClassAdj (lGraphClassSize n) (lGraphClassDegree n) (fun _ => r)
        (fun _ => 1) (lGraphPsi Q) (lGraphState k₀ b₀ k₁ b₁) = 0 := by
    intro k₀ hk₀ b₀ hb₀ k₁ hk₁ b₁ hb₁ hne₀ hne₁
    by_cases hc : k₀ < k₁ ∨ (k₀ = k₁ ∧ b₀ ≤ b₁)
    · exact hcut k₀ hk₀ b₀ hb₀ k₁ hk₁ b₁ hb₁ hc hne₀ hne₁
    · rw [lumpedCut_lGraph_swap]
      exact hcut k₁ hk₁ b₁ hb₁ k₀ hk₀ b₀ hb₀ (by omega) (by omega) (by omega)
  have hsize := classCount_univ_lGraph n
  have hfix : BirthDeathMoran.fixationProb (lGraph n) (fun _ => r) (fun _ => 1) =
      (∑ c, (classCount (lGraphClass n) univ c : ℝ) * ψ (Pi.single c 1)) /
        Fintype.card (Fin 2 × Fin n ⊕ Fin 2) := by
    refine fixationProb_eq_of_lumpedCut (A := lGraphClassAdj) (d := lGraphClassDegree n)
      (α := fun _ => r) (β := fun _ => 1) (connected_lGraph hn) (fun _ => hr) (fun _ => one_pos)
      (fun u v huv => lGraph_adj_iff n huv) (lGraphClassDegree_eq hn) ?_ ?_ ?_
    · simp only [ψ, lGraphPsi, lGraphSym, Pi.zero_apply, lt_self_iff_false, le_refl, and_self,
        or_true, ↓reduceIte, h0, mul_zero]
    · rw [hsize]
      simp [ψ, lGraphPsi, lGraphSym, lGraphClassSize, h1, hD]
    · intro m hm hm0 hms
      rw [hsize] at hm hms ⊢
      simp only [ψ]
      rw [lumpedCut_const_mul, eq_lGraphState m]
      refine mul_eq_zero_of_right _ (hcut' _ (hm (.inl 0)) _ (hm (.inr 0)) _ (hm (.inl 1)) _
        (hm (.inr 1)) ?_ ?_)
      · rintro ⟨e₀, e₁, e₂, e₃⟩
        apply hm0
        rw [eq_lGraphState m, e₀, e₁, e₂, e₃]
        funext c
        rcases c with i | i <;> fin_cases i <;> rfl
      · rintro ⟨e₀, e₁, e₂, e₃⟩
        apply hms
        rw [eq_lGraphState m, e₀, e₁, e₂, e₃]
        funext c
        rcases c with i | i <;> fin_cases i <;> rfl
  rw [hfix, hsize]
  simp [ψ, lGraphPsi, lGraphSym, lGraphClassSize, Fintype.sum_sum_type, Fin.sum_univ_two,
    Pi.single_apply]
  field_simp
  ring

/-- `lgraph_cut_simp [h₁, …, hₖ]` proves an identity for `lumpedCut` at an L-graph state: it
rewrites with `lumpedCut_lGraphState`, simplifies the neighboring states' values with `lGraphSym`,
the numeral and `if` reductions and `h₁, …, hₖ`, and closes the goal with `ring`. -/
scoped macro "lgraph_cut_simp " "[" lems:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    rw [lumpedCut_lGraphState]
    simp (config := { decide := true }) only [lGraphSym, Nat.reduceAdd, Nat.reduceSub,
      Nat.cast_ofNat, ↓reduceIte, zero_mul, mul_zero, add_zero, sub_self, $lems,*]
    ring))

end Domains.Biology.Ecology.LGraphSuppressor
