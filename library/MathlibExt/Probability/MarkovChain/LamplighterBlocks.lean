/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCube
public import MathlibExt.Probability.MarkovChain.KilledOn
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Stationary
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Walsh blocks of the switch–walk–switch lamplighter

For a row-stochastic base matrix $P$, a step refreshes the departure lamp, moves, then refreshes
the arrival lamp. When the endpoints coincide only one final bit is observed. Index the
lamp characters by subsets $S$ of the base vertices. A fair redraw at any site of $S$
has zero character average; a redraw elsewhere leaves the character unchanged. Thus the
$S$-sector acts by $P$ with the rows and columns in $S$ zeroed out.

`walsh_blocks` realizes this as an exact change of basis using Boolean-cube Fourier
inversion. `transition_power` recovers all finite-time entries, and `charpoly_principal`
collects the zero modes as well as the surviving principal matrices. The algebra works
for a general real matrix; stochasticity and detailed balance are supplied separately.
`uniform_charpoly` computes all multiplicities when the base resamples a uniform vertex.

Source: D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and
Mixing Times*, 2nd ed., §§19.1–19.2, pp. 272–274 for the model and refresh rule. Their
chapter notes (p. 278) credit Scarabotti and Tolli (2008) with spectral results. The block
calculation here is derived directly; it is not the relaxation-time comparison of Thm. 19.1.
-/

noncomputable section
open Finset Matrix BooleanCube Polynomial
open scoped BigOperators
namespace MathlibExt.Probability.Lamplighter

variable {V : Type*} [Fintype V] [DecidableEq V]
local notation "State" => V × Finset V

/-- **Set the lamp at a vertex.** The bit is the new state of this site, regardless
of its old state; all other lamps are unchanged.

Source: subset convention for the refresh in Levin and Peres,
[§19.1, pp. 272–273](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=288). -/
@[expose] public def setLamp (x : V) (b : Bool) (T : Finset V) :=
  if b then insert x T else T.erase x

/-- **Switch–walk–switch matrix.** When $P$ is row-stochastic, from $(x,T)$ refresh the lamp
at $x$ with a fair bit, move according to the row $P(x,\cdot)$, then refresh the lamp
at the new position with an independent fair bit. If the walk holds, the second bit
wins. Positions are the first coordinate; the lit set is the second.

Source: Levin and Peres, *Markov Chains and Mixing Times*, 2nd ed.,
[§§19.1–19.2, pp. 272–274](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=288).
For an arbitrary finite real matrix the formula defines entries, not necessarily probabilities. -/
@[expose] public def transition (P : Matrix V V ℝ) : Matrix State State ℝ :=
  .of fun x y ↦ ∑ b : Bool × Bool,
    if setLamp y.1 b.2 (setLamp x.1 b.1 x.2) = y.2 then P x.1 y.1 / 4 else 0

/-- **Killed base block.** $K_S(x,y)=P(x,y)$ when neither endpoint belongs to $S$, and
zero otherwise. Vertices in $S$ stay in the index type, so their zero modes are retained.

Source: defined here for the Walsh decomposition of the walk in Levin and Peres,
[§19.1, pp. 272–273](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=288). -/
public abbrev killed (P : Matrix V V ℝ) (S : Finset V) : Matrix V V ℝ := P.killedOn S

private lemma apply_piece (P : Matrix V V ℝ) (x y : V) (T : Finset V) (g : Finset V → ℝ) :
    ∑ U, transition P (x, T) (y, U) * g U = P x y / 4 *
      ∑ b : Bool × Bool, g (setLamp y b.2 (setLamp x b.1 T)) := by
  simp only [transition, of_apply, sum_mul]; rw [sum_comm, mul_sum]
  apply sum_congr rfl; intro b _; simp [ite_mul]

/-- **The lamplighter is stochastic.** A row-stochastic base gives a row-stochastic
switch–walk–switch matrix, without symmetry, laziness or irreducibility assumptions.

Source: the refresh kernel of Levin and Peres,
[§19.1, pp. 272–273](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=288);
normalization on a general base is checked here. -/
public theorem stochastic {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V) :
    transition P ∈ rowStochastic ℝ State := by
  obtain ⟨nn, mass⟩ := mem_rowStochastic_iff_sum.mp hP
  apply mem_rowStochastic_iff_sum.mpr; constructor
  · intro x y; unfold transition; simp only [of_apply]
    apply sum_nonneg; intro b _
    split_ifs
    · exact div_nonneg (nn _ _) (by norm_num)
    · exact le_rfl
  · rintro ⟨x, T⟩; rw [Fintype.sum_prod_type]; convert! mass x using 1
    apply sum_congr rfl; intro y _; simpa using apply_piece P x y T (fun _ ↦ 1)

omit [Fintype V] in
private lemma refresh_char (S T : Finset V) (v : V) :
    (∑ b : Bool, fourierChar S (setLamp v b T)) = if v ∈ S then 0 else 2 * fourierChar S T := by
  rw [Fintype.sum_bool]; simp only [setLamp, Bool.false_eq_true, ite_false, ite_true]
  by_cases hv : v ∈ S
  · have e := fourierChar_insert_of_mem_of_notMem S (T.erase v) v hv (notMem_erase _ _)
    rw [insert_erase_eq_insert] at e; simp [hv, e]
  · have ei : S ∩ insert v T = S ∩ T := by ext w; simp; grind
    have ee : S ∩ T.erase v = S ∩ T := by ext w; simp; grind
    simp [fourierChar, hv, ei, ee]; ring

/-- **Action on a Walsh sector.** Fix a target position $y$. Against the character
$\chi_S$ in the final lamp configuration, one step from $(x,T)$ has value
$K_S(x,y)\chi_S(T)$. Each fair refresh annihilates a character containing that site.

Source: derived here from Boolean-cube characters and the two endpoint refreshes in
Levin and Peres,
[§§19.1–19.2, pp. 272–274](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=288).
See also Scarabotti and Tolli (2008) on lamplighter spectra. -/
public theorem step_character (P : Matrix V V ℝ) (x y : V) (T S : Finset V) :
    ∑ U, transition P (x, T) (y, U) * fourierChar S U = killed P S x y * fourierChar S T := by
  rw [apply_piece, Fintype.sum_prod_type]; simp_rw [refresh_char]
  by_cases hy : y ∈ S
  · simp [hy, killed]
  · simp only [hy, ite_false, ← mul_sum]; rw [refresh_char]
    by_cases hx : x ∈ S <;> simp [hx, hy, killed]; ring

/-- **Transport of a killed eigenfunction.** If $K_S h=rh$, the function
$(x,T)\mapsto h(x)\chi_S(T)$ evolves by the same eigenvalue in one lamplighter step.
For nonzero $h$ it is nonzero, since every character equals one on the empty lit set.

Source: eigenfunction consequence derived here from the two-refresh chain in Levin
and Peres, [§19.2, pp. 273–274](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=289).
See Scarabotti and Tolli (2008) for the spectral approach. -/
public theorem lift_eigenfunction (P : Matrix V V ℝ) (S : Finset V) {h : V → ℝ} {r : ℝ}
    (eigen : killed P S *ᵥ h = r • h) (ne : h ≠ 0) :
    let f := fun z : State ↦ h z.1 * fourierChar S z.2
    transition P *ᵥ f = r • f ∧ f ≠ 0 := by
  intro f; constructor
  · ext ⟨x, T⟩
    have e := congrFun eigen x
    change (∑ y, killed P S x y * h y) = r * h x at e
    change (∑ z : State, transition P (x, T) z * (h z.1 * fourierChar S z.2)) =
      r * (h x * fourierChar S T)
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ y, h y * (∑ U, transition P (x, T) (y, U) * fourierChar S U) := by
        apply sum_congr rfl; intro y _; rw [mul_sum]; apply sum_congr rfl; intro U _; ring
      _ = (∑ y, killed P S x y * h y) * fourierChar S T := by
        simp_rw [step_character]; rw [sum_mul]; apply sum_congr rfl; intro y _; ring
      _ = _ := by rw [e]; ring
  · intro z; apply ne; funext x; simpa [f, fourierChar] using congrFun z (x, ∅)

/-- **Walsh synthesis on lamp configurations.** The column $(y,S)$ is supported at
position $y$ and takes value $\chi_S(T)$ at the lit set $T$. No normalization is applied;
for finite $V$, Fourier analysis divides the transpose by $2^{|V|}$.

Source: the subset characters and inversion of `BooleanCube`, applied here to the lamp
coordinate of the chain in Levin and Peres,
[§19.1](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=288). -/
@[expose] public def walsh (V : Type*) [DecidableEq V] : Matrix (V × Finset V) (V × Finset V) ℝ :=
  .of fun x y ↦ if x.1 = y.1 then fourierChar y.2 x.2 else 0

private def analysisMatrix := ((2 : ℝ) ^ Fintype.card V)⁻¹ • (walsh V)ᵀ

private lemma walsh_inverse : walsh V * analysisMatrix (V := V) = 1 := by
  ext ⟨x, T⟩ ⟨y, U⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, walsh, of_apply, analysisMatrix,
    Matrix.smul_apply, transpose_apply, smul_eq_mul]
  by_cases xy : x = y
  · subst y
    have inv := fourier_inversion (univ : Finset V) (fun W ↦ if W = U then (1 : ℝ) else 0) T
      (by simp)
    simp only [powerset_univ, fourierCoeff, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, ite_true, card_univ] at inv
    simp [Matrix.one_apply, div_eq_mul_inv] at inv ⊢
    simpa [mul_assoc, mul_comm, mul_left_comm] using inv.symm
  · rw [Matrix.one_apply_ne (by simp [xy])]
    apply sum_eq_zero; intro v _; by_cases h : x = v
    · subst v; simp [Ne.symm xy]
    · simp [h]

private lemma intertwines (P : Matrix V V ℝ) :
    transition P * walsh V = walsh V * blockDiagonal (killed P) := by
  ext ⟨x, T⟩ ⟨y, S⟩
  calc
    _ = ∑ U, transition P (x, T) (y, U) * fourierChar S U := by
      simp [Matrix.mul_apply, Fintype.sum_prod_type, walsh, mul_ite]
    _ = killed P S x y * fourierChar S T := step_character P x y T S
    _ = _ := by
      symm; rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single x]
      · simp [walsh, blockDiagonal_apply, mul_ite, mul_comm]
      · intro v _ ne; simp [walsh, Ne.symm ne]
      · simp

/-- **Walsh block decomposition.** Conjugation by lamp Fourier synthesis yields a block
diagonal matrix indexed by all subsets $S$, with full-size killed base block $K_S$.
This is a matrix identity, including the zero rows and columns at killed sites.

Source: proved here for the switch–walk–switch model of Levin and Peres,
[§§19.1–19.2, pp. 272–274](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=288).
Scarabotti and Tolli (2008) studied lamplighter spectra. -/
public theorem walsh_blocks (P : Matrix V V ℝ) :
    ((2 : ℝ) ^ Fintype.card V)⁻¹ • (walsh V)ᵀ * transition P * walsh V =
      blockDiagonal (killed P) := by
  have other := mul_eq_one_comm.mp (walsh_inverse (V := V))
  change analysisMatrix * transition P * walsh V = _
  rw [Matrix.mul_assoc, intertwines, ← Matrix.mul_assoc, other, one_mul]

private lemma pow_intertwines (P : Matrix V V ℝ) (t : ℕ) :
    transition P ^ t * walsh V = walsh V * (blockDiagonal (killed P)) ^ t :=
  ((show SemiconjBy (walsh V) (blockDiagonal (killed P)) (transition P) from
    (intertwines P).symm).pow_right t).symm

/-- **Entries of transition powers from killed powers.** At each integer time $t\ge0$, the entry
from $(x,T)$ to $(y,U)$ is the inverse Walsh sum of the entries $K_S^t(x,y)$,
weighted by $\chi_S(T)\chi_S(U)/2^{|V|}$. In particular the zero-step convention is
the identity on the entire state space, even at killed vertices. For a row-stochastic
base the entries are transition probabilities.

Source: obtained here by iterating the Walsh action and applying Boolean-cube inversion
to the switch–walk–switch model in Levin and Peres,
[§19.1, pp. 272–273](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=288). -/
public theorem transition_power (P : Matrix V V ℝ) (t : ℕ) (x y : V) (T U : Finset V) :
    (transition P ^ t) (x, T) (y, U) = (∑ S : Finset V, fourierChar S T * fourierChar S U *
      (killed P S ^ t) x y) / (2 : ℝ) ^ Fintype.card V := by
  have eq : transition P ^ t =
      walsh V * blockDiagonal (fun S ↦ killed P S ^ t) * analysisMatrix := by
    rw [show blockDiagonal (fun S ↦ killed P S ^ t) = (blockDiagonal (killed P)) ^ t
      from blockDiagonal_pow ..,
      ← pow_intertwines, Matrix.mul_assoc, walsh_inverse, mul_one]
  rw [eq, Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single y]
  · rw [sum_div]; apply sum_congr rfl; intro S _
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, analysisMatrix, Matrix.smul_apply,
      smul_eq_mul, transpose_apply, walsh, of_apply, blockDiagonal_apply',
      mul_ite, ite_mul, mul_zero, zero_mul, ite_true]
    rw [sum_eq_single x]
    · simp [div_eq_mul_inv]; ring
    · intro v _ vne; simp [Ne.symm vne]
    · simp
  · intro v _ vne; simp [analysisMatrix, walsh, Ne.symm vne]
  · simp

private lemma blocks_charpoly (B : Finset V → Matrix V V ℝ) :
    (blockDiagonal B).charpoly = ∏ S, (B S).charpoly := by
  have eq : (blockDiagonal B).charmatrix = blockDiagonal (fun S ↦ (B S).charmatrix) := by
    ext ⟨x, T⟩ ⟨y, U⟩; by_cases e : T = U
    · subst U; simp [charmatrix_apply, diagonal_apply]
    · simp [blockDiagonal_apply, e]
  rw [Matrix.charpoly, eq, det_blockDiagonal]; rfl

/-- **Characteristic polynomial of the lamplighter.** Each lamp character contributes
one full-size base block: $\det(zI-\Upsilon)=\prod_{S\subseteq V}\det(zI-K_S)$.
The identity includes algebraic multiplicities and needs no reversibility assumption.

Source: proved here by similarity and the determinant of a block diagonal matrix.
Scarabotti and Tolli (2008) studied lamplighter spectra; for the model see Levin and
Peres, [§19.1 and ch. 19 Notes](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=288). -/
public theorem charpoly_blocks (P : Matrix V V ℝ) :
    (transition P).charpoly = ∏ S : Finset V, (killed P S).charpoly := by
  rw [← blocks_charpoly, ← walsh_blocks]
  change _ = (analysisMatrix * transition P * walsh V).charpoly
  rw [charpoly_mul_comm _ (walsh V), ← Matrix.mul_assoc, walsh_inverse, one_mul]

/-- **Killed sites contribute explicit zero factors.** The block for $S$ contributes
$z^{|S|}$ times the characteristic polynomial of the principal submatrix of $P$ on
$V\setminus S$. Thus deleting killed vertices without restoring those powers would lose
zero factors; the surviving submatrix may contribute further zero roots, counted with
algebraic multiplicity. It need not be diagonalizable.

Source: principal-submatrix form derived here from the Walsh decomposition of the
switch–walk–switch model, Levin and Peres,
[§19.1, pp. 272–273](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=288). -/
public theorem killed_charpoly (P : Matrix V V ℝ) (S : Finset V) :
    (killed P S).charpoly = X ^ S.card *
      (P.submatrix (fun x : {v // v ∉ S} ↦ x.val) (fun x : {v // v ∉ S} ↦ x.val)).charpoly := by
  let e := Equiv.sumCompl (fun v ↦ v ∈ S)
  rw [← charpoly_reindex e.symm]
  have eq : reindex e.symm e.symm (killed P S) = fromBlocks (0 : Matrix S S ℝ) 0 0
      (P.submatrix (fun x : {v // v ∉ S} ↦ x.val) (fun x : {v // v ∉ S} ↦ x.val)) := by
    ext (x | x) (y | y) <;> simp [e, reindex_apply, killed, submatrix_apply, x.property, y.property]
  rw [eq, charpoly_fromBlocks_zero₁₂, charpoly_zero, Fintype.card_coe]

/-- **Principal-submatrix factorization with all forced zero modes.** On $N$ base
vertices, the lamplighter polynomial has a factor $z^{N2^{N-1}}$ before counting any
zeros of the principal submatrices on the surviving sites. The remaining factor is the
product of those principal characteristic polynomials, one for each set of killed sites.

Source: derived here by collecting the killed-site contributions in the Walsh blocks.
For the model see Levin and Peres,
[§19.1, pp. 272–273](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=288). -/
public theorem charpoly_principal (P : Matrix V V ℝ) :
    (transition P).charpoly = X ^ (Fintype.card V * 2 ^ (Fintype.card V - 1)) *
      ∏ S : Finset V, (P.submatrix (fun x : {v // v ∉ S} ↦ x.val)
        (fun x : {v // v ∉ S} ↦ x.val)).charpoly := by
  rw [charpoly_blocks]; simp_rw [killed_charpoly]; rw [prod_mul_distrib, prod_pow_eq_pow_sum]
  congr 2; rw [← Nat.sum_range_mul_choose]
  have eq := sum_powerset (univ : Finset V) (fun S ↦ S.card)
  rw [powerset_univ, card_univ] at eq; rw [eq]; apply sum_congr rfl; intro i _
  simpa only [nsmul_eq_mul, card_univ, mul_comm, id_eq, Nat.cast_id] using
    sum_powersetCard i (univ : Finset V) id

/-- **Reversible lamplighter weights.** Detailed balance of $P$ with $\pi$ lifts to
uniform lamps independent of the position, with weight $2^{-|V|}\pi(x)$ at $(x,T)$.
No positivity is needed for this algebraic balance equation.

Source: Levin and Peres,
[§19.1, p. 273](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=289)
for the product stationary measure and reversibility of the two-refresh walk. -/
public theorem detailed_balance {P : Matrix V V ℝ} {π : V → ℝ}
    (bal : ProbabilityTheory.IsDetailedBalance π P) :
    ProbabilityTheory.IsDetailedBalance (fun z : State ↦ π z.1 / (2 : ℝ) ^ Fintype.card V)
      (transition P) := by
  rintro ⟨x, T⟩ ⟨y, U⟩
  have hx := transition_power P 1 x y T U; have hy := transition_power P 1 y x U T
  simp only [pow_one] at hx hy; rw [hx, hy]; dsimp only
  let d := (2 : ℝ) ^ Fintype.card V
  change π x / d * (_ / d) = π y / d * (_ / d)
  rw [div_mul_div_comm, div_mul_div_comm, mul_sum, mul_sum]; congr 1; apply sum_congr rfl; intro S _
  by_cases xx : x ∈ S <;> by_cases yy : y ∈ S <;> simp [killed, xx, yy]
  linear_combination fourierChar S T * fourierChar S U * bal x y

/-- **Real spectral values.** A real number lies in the spectrum of the lamplighter
matrix exactly when it belongs to the spectrum of at least one killed base block. The
polynomial product gives the stronger multiplicity statement even without real splitting.

Source: consequence proved here of the Walsh decomposition for the model in Levin and
Peres, [§19.1](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=288);
Scarabotti and Tolli (2008) on lamplighter spectra. -/
public theorem mem_spectrum_iff (P : Matrix V V ℝ) (r : ℝ) :
    r ∈ spectrum ℝ (transition P) ↔ ∃ S : Finset V, r ∈ spectrum ℝ (killed P S) := by
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, charpoly_blocks,
    Polynomial.eval_prod, Finset.prod_eq_zero_iff, mem_univ, true_and]

private lemma uniform_block [Nonempty V] (S : Finset V) :
    (killed (.of fun _ _ : V ↦ (Fintype.card V : ℝ)⁻¹) S).charpoly =
      X ^ (Fintype.card V - 1) *
        (X - C ((Fintype.card V - S.card : ℕ) / (Fintype.card V : ℝ))) := by
  let u (x : V) : ℝ := if x ∈ S then 0 else 1
  let v (x : V) : ℝ := if x ∈ S then 0 else (Fintype.card V : ℝ)⁻¹
  have e : killed (.of fun _ _ : V ↦ (Fintype.card V : ℝ)⁻¹) S = vecMulVec u v := by
    ext x y; by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [killed, vecMulVec, u, v, hx, hy]
  have uv : u ⬝ᵥ v = ((Fintype.card V - S.card : ℕ) : ℝ) / (Fintype.card V : ℝ) := by
    have eq (i : V) : u i * v i = if i ∈ Sᶜ then (Fintype.card V : ℝ)⁻¹ else 0 := by
      by_cases h : i ∈ S <;> simp [u, v, h]
    simp only [dotProduct, eq, ← sum_filter, sum_const, nsmul_eq_mul,
      filter_mem_eq_inter, univ_inter, Finset.card_compl, div_eq_mul_inv]
  rw [e, charpoly_vecMulVec, uv, ← Polynomial.C_mul', mul_sub, ← pow_succ,
    Nat.sub_add_cancel (show 1 ≤ Fintype.card V from Fintype.card_pos)]; ring

/-- **Spectrum polynomial for uniform jumps.** Suppose the next base vertex is sampled
uniformly from all $N>0$ vertices, including the current one. A character involving $k$
lamps gives a block with polynomial $z^{N-1}(z-(N-k)/N)$; there are $\binom Nk$ such
blocks. The all-lamps block is zero. This is the base walk *with* self-loops, not the
simple walk which excludes its current vertex.

Source: complete-graph specialization computed here from the rank-one blocks. Levin
and Peres, [ch. 19 Notes, p. 278](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=294),
credit Scarabotti and Tolli (2008) with complete-graph and cycle spectra. -/
public theorem uniform_charpoly (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    (transition (.of fun _ _ : V ↦ (Fintype.card V : ℝ)⁻¹)).charpoly =
      ∏ k ∈ range (Fintype.card V + 1), (X ^ (Fintype.card V - 1) *
        (X - C ((Fintype.card V - k : ℕ) / (Fintype.card V : ℝ)))) ^
          ((Fintype.card V).choose k) := by
  rw [charpoly_blocks]; simp_rw [uniform_block]
  let f (k : ℕ) : Polynomial ℝ :=
    X ^ (Fintype.card V - 1) * (X - C ((Fintype.card V - k : ℕ) / (Fintype.card V : ℝ)))
  change (∏ S : Finset V, f S.card) = _
  have eq := prod_powerset (univ : Finset V) (fun S ↦ f S.card)
  simpa only [powerset_univ, prod_powersetCard, card_univ] using eq

end MathlibExt.Probability.Lamplighter
