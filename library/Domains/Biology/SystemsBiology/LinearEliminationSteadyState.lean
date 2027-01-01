/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.LaplacianDynamicsMatrixTree
public import MathlibExt.Algebra.MvPolynomial.ClearSubstitution
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.ReachableRoot
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Steady-state elimination in connected-component coordinates

Use one labelled graph per component, not an arbitrary grouping of the variables. In a cut the
normalization fixes total concentration. In an open component the root is the extra vertex and
has activity one. All remaining equations, including the remaining conservation laws, are
polynomials in the full coordinates. The numerator after rational substitution suffices on the
positive core orthant; division by zero is never used there.
-/

@[expose] public section

namespace SystemsBiology.LinearElimination

open Finset Matrix MvPolynomial
open MathlibExt.Biology.Dynamics.SystemsBiology
open WantedExt.Biology.LaplacianDynamicsMatrixTreeWanted (rateMatrix)

/-- A block of the labelled Laplacian for elimination. `weight i j` is the sum
of mass-action labels on transitions from `i` to `j`, in the core variables `C` with rate
constants in the coefficients. The vertex type `V` includes the auxiliary vertex in the open
case. A cut uses a prescribed nonnegative total; an open block uses its auxiliary vertex as root.

Sources: Feliu and Wiuf, SIAM J. Appl. Math. 72 (2012), §8, equation (8.8) and Propositions 8.9
and 8.11, https://doi.org/10.1137/110847305. -/
structure Component (C V : Type*) where
  /-- Polynomial label from `i` to `j`; zero means there is no contributing edge.

Sources: Feliu and Wiuf (2012), §8, equations (8.2)–(8.4). -/
  weight : V → V → MvPolynomial C ℝ
  /-- Every coefficient of every edge polynomial is nonnegative.

Sources: Feliu and Wiuf (2012), §§2, 8, Lemma 8.3 (off-diagonal labels). -/
  coeff_nonneg : ∀ i j m, 0 ≤ (weight i j).coeff m
  /-- Reference species in a cut, auxiliary vertex in an open component.

Sources: Feliu and Wiuf (2012), §8, Propositions 8.9 and 8.11. -/
  root : V
  /-- `some T` prescribes the cut total `T ≥ 0`; `none` fixes the auxiliary activity at one.

Sources: Feliu and Wiuf (2012), §8, equation (8.8) and Propositions 8.9 and 8.11. -/
  cutTotal : Option NNReal

namespace Component

variable {C V : Type*} [Fintype V] [DecidableEq V]

/-- A rooted spanning tree is a parent map reaching the chosen root by iteration, with
nonzero label at every non-root edge. Diagonal labels play no role.

Sources: Feliu and Wiuf (2012), §2 and Propositions 8.9, 8.11. -/
def HasRootedTree (B : Component C V) : Prop :=
  ∃ t, IsInTree B.root t ∧ ∀ i, i ≠ B.root → B.weight i (t i) ≠ 0

/-- For a finite block, `tree j` sums the products of non-root edge labels over parent maps
whose iterates reach `j` and which fix `j`. Absent edges contribute zero.

Sources: Feliu and Wiuf (2012), §8, equations (8.6)–(8.8) and Proposition 8.11. -/
noncomputable def tree (B : Component C V) (j : V) : MvPolynomial C ℝ := by
  classical
  exact ∑ t ∈ univ.filter (IsInTree j), ∏ i ∈ univ.erase j, B.weight i (t i)

/-- For a finite block, the common denominator is the sum of all rooted tree polynomials in
a cut, or the tree polynomial of the auxiliary vertex in an open block.

Sources: Feliu and Wiuf (2012), §8, equations (8.6)–(8.8) and Proposition 8.11. -/
noncomputable def denominator (B : Component C V) : MvPolynomial C ℝ :=
  match B.cutTotal with | some _ => ∑ j, B.tree j | none => B.tree B.root

/-- In a finite block the numerator for `j` is its tree polynomial multiplied by the cut total,
or its tree polynomial alone in the open case.

Sources: Feliu and Wiuf (2012), §8, equations (8.6)–(8.8) and Proposition 8.11. -/
noncomputable def numerator (B : Component C V) (j : V) : MvPolynomial C ℝ :=
  match B.cutTotal with | some T => MvPolynomial.C (T : ℝ) * B.tree j | none => B.tree j

/-- The evaluated row generator has off-diagonal entries `weight i j (y)` and diagonal entries
the negative sums of the outgoing off-diagonal entries. Its transpose is the column Laplacian.

Sources: Feliu and Wiuf (2012), §§2, 8, equations (8.2)–(8.4). -/
noncomputable def generator (B : Component C V) (y : C → ℝ) : Matrix V V ℝ :=
  rateMatrix (fun i j => eval y (B.weight i j))

/-- The block activities satisfy the stationary row equation and either sum to their prescribed
cut total or take value one at the auxiliary root of the open component.

Sources: Feliu and Wiuf (2012), §8, Propositions 8.9 and 8.11. -/
def Balanced (B : Component C V) (y : C → ℝ) (u : V → ℝ) : Prop :=
  u ᵥ* B.generator y = 0 ∧
    match B.cutTotal with | some T => ∑ i, u i = (T : ℝ) | none => u B.root = 1

omit [Fintype V] [DecidableEq V] in
private theorem label_nonneg (B : Component C V) {y : C → ℝ} (hy : ∀ c, 0 < y c) (i j : V) :
    0 ≤ eval y (B.weight i j) := by
  rw [MvPolynomial.eval_eq]
  exact sum_nonneg fun m _ => mul_nonneg (B.coeff_nonneg i j m)
    (prod_nonneg fun c _ => pow_nonneg (hy c).le _)

omit [Fintype V] [DecidableEq V] in
private theorem label_pos (B : Component C V) {y : C → ℝ} (hy : ∀ c, 0 < y c) {i j : V}
    (h : B.weight i j ≠ 0) : 0 < eval y (B.weight i j) := by
  rw [MvPolynomial.eval_eq]
  exact sum_pos (fun m hm => mul_pos (lt_of_le_of_ne (B.coeff_nonneg i j m)
    (MvPolynomial.mem_support_iff.mp hm).symm) (prod_pos fun c _ => pow_pos (hy c) _))
    (MvPolynomial.support_nonempty.mpr h)

/-- For a finite component at strictly positive values of the core variables, its generator has
nonnegative off-diagonal entries and zero row sums.

Sources: Feliu and Wiuf (2012), §8, Lemma 8.3 and the augmented Laplacian of Proposition 8.10. -/
theorem rate_valid (B : Component C V) {y : C → ℝ} (hy : ∀ c, 0 < y c) :
    ProbabilityTheory.IsRateMatrix (B.generator y) :=
  WantedExt.Biology.LaplacianDynamicsMatrixTreeWanted.rate_valid _ (B.label_nonneg hy)

omit [Fintype V] [DecidableEq V] in
private theorem tree_step_ne {j : V} {t : V → V} (ht : IsInTree j t) {i : V} (hi : i ≠ j) :
    i ≠ t i := by
  intro h
  obtain ⟨n, hn⟩ := ht.2 i
  rw [Function.iterate_fixed h.symm] at hn
  exact hi hn

private theorem tree_eval (B : Component C V) (y : C → ℝ) (j : V) :
    eval y (B.tree j) = treeWeight (B.generator y) j := by
  classical
  simp only [tree, treeWeight, eval_sum, eval_prod]
  apply sum_congr rfl
  intro t ht
  apply prod_congr rfl
  intro i hi
  simp [generator, rateMatrix, tree_step_ne (mem_filter.mp ht).2 (ne_of_mem_erase hi)]

private theorem tree_nonneg (B : Component C V) {y : C → ℝ} (hy : ∀ c, 0 < y c) (j : V) :
    0 ≤ eval y (B.tree j) := by
  classical
  simp only [tree, eval_sum, eval_prod]
  exact sum_nonneg fun _ _ => prod_nonneg fun _ _ => B.label_nonneg hy _ _

private theorem root_facts (B : Component C V) (h : B.HasRootedTree) {y : C → ℝ}
    (hy : ∀ c, 0 < y c) : 0 < eval y (B.tree B.root) ∧
      ∀ i, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < B.generator y a b) i B.root := by
  classical
  obtain ⟨t, ht, hw⟩ := h
  constructor
  · simp only [tree, eval_sum, eval_prod]
    apply sum_pos' (fun _ _ => prod_nonneg fun _ _ => B.label_nonneg hy _ _)
    exact ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩,
      prod_pos fun i hi => B.label_pos hy (hw i (ne_of_mem_erase hi))⟩
  · have walk (n : ℕ) (i : V) (hi : t^[n] i = B.root) :
        Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < B.generator y a b) i B.root := by
      induction n generalizing i with
      | zero =>
        change i = B.root at hi
        rw [hi]
      | succ n ih =>
        by_cases hr : i = B.root
        · subst i; exact Relation.ReflTransGen.refl
        · have hn := tree_step_ne ht hr
          have hp : 0 < B.generator y i (t i) := by
            simpa [generator, rateMatrix, hn] using B.label_pos hy (hw i hr)
          exact (Relation.ReflTransGen.single ⟨hn, hp⟩).trans
            (ih (t i) (by simpa only [Function.iterate_succ_apply] using hi))
    intro i
    obtain ⟨n, hn⟩ := ht.2 i
    exact walk n i hn

/-- For a finite block admitting a labelled tree to its designated root, at every strictly
positive core assignment the common denominator is strictly positive, every numerator is
nonnegative, and the full balance and normalization equations hold exactly at their ratios.
A zero cut total and zero weights at other roots are allowed.

Sources: Feliu and Wiuf (2012), §§8–9, Propositions 8.9 and 8.11,
https://doi.org/10.1137/110847305. -/
theorem elimination (B : Component C V) (ht : B.HasRootedTree) {y : C → ℝ}
    (hy : ∀ c, 0 < y c) : 0 < eval y B.denominator ∧ (∀ j, 0 ≤ eval y (B.numerator j)) ∧
      ∀ u, B.Balanced y u ↔ ∀ j, u j = eval y (B.numerator j) / eval y B.denominator := by
  classical
  let w := fun j => eval y (B.tree j)
  have hw : w ᵥ* B.generator y = 0 := by
    have hh : w = treeWeight (B.generator y) := funext (B.tree_eval y)
    rw [hh, treeWeight_vecMul_eq_zero (B.rate_valid hy).sum_row]
  obtain ⟨hr, hp⟩ := B.root_facts ht hy
  have hwr : 0 < w B.root := hr
  have hs : 0 < ∑ j, w j := lt_of_lt_of_le hwr
    (single_le_sum (fun j _ => B.tree_nonneg hy j) (mem_univ B.root))
  have unique (u : V → ℝ) (hu : u ᵥ* B.generator y = 0) : ∃ a : ℝ, u = a • w := by
    refine ⟨u B.root / w B.root,
      (B.rate_valid hy).stationary_ext_of_reachable_root B.root hp hu ?_ ?_⟩
    · rw [smul_vecMul, hw, smul_zero]
    · simp [Pi.smul_apply, smul_eq_mul, hwr.ne']
  cases hm : B.cutTotal with
  | none =>
    simp only [denominator, numerator, Balanced, hm]
    refine ⟨hr, B.tree_nonneg hy, fun u => ⟨?_, ?_⟩⟩
    · rintro ⟨hu, h1⟩
      obtain ⟨a, ha⟩ := unique u hu
      have he : a * w B.root = 1 := by simpa [ha] using h1
      intro j
      change u j = w j / w B.root
      rw [ha, Pi.smul_apply, smul_eq_mul, eq_div_iff hwr.ne']
      calc a * w j * w B.root = (a * w B.root) * w j := by ring
           _ = w j := by rw [he, one_mul]
    · intro h
      have he : u = (w B.root)⁻¹ • w := funext fun j => by
        simpa [w, div_eq_mul_inv, mul_comm] using h j
      exact ⟨by rw [he, smul_vecMul, hw, smul_zero], by simpa [hr.ne'] using h B.root⟩
  | some T =>
    simp only [denominator, numerator, Balanced, hm, eval_sum, eval_mul, eval_C]
    refine ⟨hs, fun j => mul_nonneg T.2 (B.tree_nonneg hy j), fun u => ⟨?_, ?_⟩⟩
    · rintro ⟨hu, hT⟩
      obtain ⟨a, ha⟩ := unique u hu
      have he : a * (∑ j, w j) = T := by simpa [ha, Finset.mul_sum] using hT
      intro j
      change u j = T * w j / (∑ k, w k)
      rw [ha, Pi.smul_apply, smul_eq_mul, eq_div_iff hs.ne', ← he]
      ring
    · intro h
      have he : u = ((T : ℝ) / ∑ j, w j) • w := funext fun j => by
        simpa [w, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h j
      refine ⟨by rw [he, smul_vecMul, hw, smul_zero], ?_⟩
      simp [he, ← Finset.mul_sum, hs.ne']

private theorem tree_coeff (B : Component C V) (j : V) (m : C →₀ ℕ) :
    0 ≤ (B.tree j).coeff m := by
  classical
  have hp (f : V → MvPolynomial C ℝ) (hf : ∀ i n, 0 ≤ (f i).coeff n) (s : Finset V) :
      ∀ n, 0 ≤ (∏ i ∈ s, f i).coeff n := by
    induction s using Finset.induction_on with
    | empty =>
      intro n
      rw [prod_empty, coeff_one]
      split <;> norm_num
    | insert i s hi ih =>
      intro n
      rw [prod_insert hi, coeff_mul]
      exact sum_nonneg fun a _ => mul_nonneg (hf i a.1) (ih a.2)
  rw [tree, coeff_sum]
  exact sum_nonneg fun t _ => hp (fun i => B.weight i (t i)) (fun i => B.coeff_nonneg i (t i)) _ m

/-- For a finite component having a labelled spanning tree to its root, its denominator is a
nonzero polynomial with nonnegative coefficients. Every numerator also has nonnegative
coefficients (it may be the zero polynomial). Thus each tree ratio is zero or S-positive, as
a statement about coefficients and not merely about pointwise values.

Sources: Feliu and Wiuf (2012), §2 (S-positivity), §8, Propositions 8.9 and 8.11. -/
theorem treeRatio_coefficients (B : Component C V) (h : B.HasRootedTree) :
    (B.denominator ≠ 0 ∧ ∀ m, 0 ≤ B.denominator.coeff m) ∧
      ∀ j m, 0 ≤ (B.numerator j).coeff m := by
  have hp := (B.elimination h (y := fun _ => 1) (fun _ => zero_lt_one)).1
  have hd : B.denominator ≠ 0 := fun he => by simp [he] at hp
  refine ⟨⟨hd, ?_⟩, ?_⟩
  · intro m
    cases ht : B.cutTotal with
    | none => simpa only [denominator, ht] using B.tree_coeff B.root m
    | some t =>
      simp only [denominator, ht, coeff_sum]
      exact sum_nonneg fun j _ => B.tree_coeff j m
  · intro j m
    cases ht : B.cutTotal with
    | none => simpa only [numerator, ht] using B.tree_coeff j m
    | some t =>
      simp only [numerator, ht, coeff_C_mul]
      exact mul_nonneg t.2 (B.tree_coeff j m)

end Component

/-- **Connected-component linear elimination at steady state.** In component coordinates `(y,u)`
the remaining steady-state and conservation equations are polynomials `P e` in core and block
coordinates, including any fixed auxiliary coordinates. Each finite block has its own vertices,
edge labels in the core variables alone, a cut total or a unit auxiliary vertex, and a spanning
tree to the specified root. Thus there are no transition edges between blocks. There are
polynomials `reduced e` in the core coordinates alone so that for every strictly positive `y`,
the nonnegative full solutions are exactly the graph of the explicit tree-ratio lift over the
zeros of `reduced`. In particular projection and that lift are mutually inverse on solutions.

Sources: Feliu and Wiuf, SIAM J. Appl. Math. 72 (2012), Theorem 9.1 and its proof,
https://doi.org/10.1137/110847305. This is the specialization in which every retained species
has positive concentration. The paper requires positivity only on $C_\alpha^c$: by equation (8.1),
those outside species that interact with or produce an eliminated species. -/
theorem connectedComponentElimination {C I E : Type*} {V : I → Type*}
    [∀ b, Fintype (V b)] [∀ b, DecidableEq (V b)]
    (B : ∀ b, Component C (V b)) (ht : ∀ b, (B b).HasRootedTree)
    (P : E → MvPolynomial (C ⊕ Sigma V) ℝ) :
    ∃ reduced : E → MvPolynomial C ℝ, ∀ (y : C → ℝ) (u : Sigma V → ℝ) (_hy : ∀ c, 0 < y c),
      ((∀ s, 0 ≤ u s) ∧ (∀ b, (B b).Balanced y (fun j => u ⟨b,j⟩)) ∧
        (∀ e, eval (Sum.elim y u) (P e) = 0)) ↔
      ((∀ e, eval y (reduced e) = 0) ∧
        ∀ s, u s = eval y ((B s.1).numerator s.2) / eval y (B s.1).denominator) := by
  classical
  let n : C ⊕ Sigma V → MvPolynomial C ℝ := Sum.elim X (fun s => (B s.1).numerator s.2)
  let d : C ⊕ Sigma V → MvPolynomial C ℝ := Sum.elim (fun _ => 1) (fun s => (B s.1).denominator)
  choose A D h using fun e => MvPolynomial.exists_fraction_after_substitution n d (P e)
  refine ⟨A, fun y u hy => ?_⟩
  have hb := fun b => (B b).elimination (ht b) hy
  have hd : ∀ i, eval y (d i) ≠ 0 := by
    rintro (c | s)
    · simp [d]
    · exact (hb s.1).1.ne'
  have residual (hu : ∀ s : Sigma V,
      u s = eval y ((B s.1).numerator s.2) / eval y (B s.1).denominator) (e : E) :
      eval (Sum.elim y u) (P e) = 0 ↔ eval y (A e) = 0 := by
    have hh : Sum.elim y u = fun i => eval y (n i) / eval y (d i) := by
      funext i
      cases i with
      | inl c => simp [n,d]
      | inr s => exact hu s
    rw [hh, (h e y fun i _ => hd i).2, div_eq_zero_iff]
    simp [(h e y fun i _ => hd i).1]
  constructor
  · rintro ⟨_, hbal, hP⟩
    have hu := fun s : Sigma V => ((hb s.1).2.2 _).1 (hbal s.1) s.2
    exact ⟨fun e => (residual hu e).1 (hP e), hu⟩
  · rintro ⟨hP, hu⟩
    refine ⟨?_, fun b => ((hb b).2.2 _).2 (fun j => hu ⟨b,j⟩),
      fun e => (residual hu e).2 (hP e)⟩
    intro s
    rw [hu s]
    exact div_nonneg ((hb s.1).2.1 s.2) (hb s.1).1.le

open MathlibExt.Biology.Dynamics.ComplexBalanced

/-- The three unit-rate reactions `A → B`, `B → A`, `B + X → X`, with `A,B,X` numbered
`0,1,2`. The core species `X` is unchanged in every reaction.

Sources: Example derived here to test strict positivity when the connected components in
Feliu and Wiuf (2012), Corollary 9.2, are replaced by arbitrary blocks. -/
def splitNetwork : ReactionNetwork (Fin 3) (Fin 3) where
  src := ![![1,0,0], ![0,1,0], ![0,1,1]]
  prod := ![![0,1,0], ![1,0,0], ![0,0,1]]

/-- At unit rates and positive core concentration `X = 1`, the non-interacting set `{A,B}`
in `splitNetwork` has one connected component (`A → B` and `B → A`). If partitioned instead
into singletons, each singleton has both a creation and a destruction reaction, hence both
arrows to and from its auxiliary vertex: on each two-vertex augmented graph every vertex
reaches every other. Here `false` denotes the auxiliary vertex and `true` the species. Yet the
full steady-state equations hold exactly at `A = B = 0`. Thus a nonnegative steady state with
positive core exists, but no strictly positive one does at that same core value.

Sources: Counterexample derived here to the arbitrary-partition strict-positivity reading of
Feliu and Wiuf (2012), Corollary 9.2. It does not refute the nonnegative bijection of Theorem 9.1
or the corollary applied to the actual connected components. -/
theorem arbitraryPartition_counterexample :
    (∀ r, splitNetwork.src r 0 + splitNetwork.src r 1 ≤ 1 ∧
      splitNetwork.prod r 0 + splitNetwork.prod r 1 ≤ 1) ∧
    (splitNetwork.src 0 0 = 1 ∧ splitNetwork.prod 0 1 = 1 ∧
      splitNetwork.src 1 1 = 1 ∧ splitNetwork.prod 1 0 = 1) ∧
    (∀ i : Fin 2, (∃ r, splitNetwork.src r i.castSucc = 0 ∧ splitNetwork.prod r i.castSucc = 1) ∧
      (∃ r, splitNetwork.src r i.castSucc = 1 ∧ splitNetwork.prod r i.castSucc = 0)) ∧
    (∀ (i : Fin 2) (v w : Bool), Relation.ReflTransGen (fun a b : Bool =>
      a ≠ b ∧ ∃ r, splitNetwork.src r i.castSucc = a.toNat ∧
        splitNetwork.prod r i.castSucc = b.toNat) v w) ∧
    ∀ a b : ℝ, splitNetwork.massActionField (fun _ => 1) ![a,b,1] = 0 ↔ a = 0 ∧ b = 0 := by
  have hio : ∀ i : Fin 2,
      (∃ r, splitNetwork.src r i.castSucc = 0 ∧ splitNetwork.prod r i.castSucc = 1) ∧
      (∃ r, splitNetwork.src r i.castSucc = 1 ∧ splitNetwork.prod r i.castSucc = 0) := by decide
  refine ⟨by decide, by decide, hio, ?_, fun a b => ?_⟩
  · intro i v w
    cases v <;> cases w
    · exact .refl
    · exact .single ⟨by decide, (hio i).1⟩
    · exact .single ⟨by decide, (hio i).2⟩
    · exact .refl
  have hfield : splitNetwork.massActionField (fun _ => 1) ![a,b,1] = ![b-a,a-2*b,0] := by
    ext i
    fin_cases i <;> norm_num [ReactionNetwork.massActionField, splitNetwork,
      Fin.sum_univ_succ, Fin.prod_univ_succ] <;> ring
  rw [hfield]
  constructor
  · intro h
    have h₀ : b - a = 0 := congrFun h 0
    have h₁ : a - 2 * b = 0 := congrFun h 1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    ext i
    fin_cases i <;> norm_num

end SystemsBiology.LinearElimination
