/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open scoped BigOperators

namespace WantedExt.Biology.ProteinFamilyPottsWanted

/-- The independent-site probability `∏ i, f_i(a_i)` of a sequence `a` with column
frequencies `f`. Figliuzzi et al. define `P_IND(a) = ∏ i, f_i(a_i)` for the regularized column
frequencies `f_i` of the alignment (Eq. 8). -/
noncomputable def profileProbability {L q : ℕ} (f : Fin L → Fin q → ℝ)
    (a : Fin L → Fin q) : ℝ :=
  ∏ i, f i (a i)

/-- The profile score `∑ i, log f_i(a_i)` of a sequence `a`: single-site fields equal to log
frequencies, with the logarithm's value at nonpositive entries a convention. Figliuzzi et al.
take `φ_i(a) = log f_i(a)` for the regularized column frequencies (Eq. 9). -/
noncomputable def profileScore {L q : ℕ} (f : Fin L → Fin q → ℝ)
    (a : Fin L → Fin q) : ℝ :=
  ∑ i, Real.log (f i (a i))

/-- Symmetric extension of the upper-triangular coupling table: the coupling of sites `i`, `j`
with residues `x`, `y` is `J_ij(x, y)` for `i < j`, `J_ji(y, x)` for `i > j`, and `0` for
`i = j`. -/
noncomputable def coupling {L q : ℕ} (J : Fin L → Fin L → Fin q → Fin q → ℝ)
    (i j : Fin L) (x y : Fin q) : ℝ :=
  if i < j then J i j x y else if j < i then J j i y x else 0

/-- The pairwise Potts score `∑ i, h_i(a_i) + ∑ i < j, J_ij(a_i, a_j)` of a sequence `a`,
counting each distinct pair of sites once. The source sums couplings over `1 ≤ i ≤ j ≤ L`
(Figliuzzi et al., Eqs. 3 and 11); here diagonal terms are absorbed into the fields. -/
noncomputable def pottsScore {L q : ℕ} (h : Fin L → Fin q → ℝ)
    (J : Fin L → Fin L → Fin q → Fin q → ℝ) (a : Fin L → Fin q) : ℝ :=
  (∑ i, h i (a i)) +
    ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), J i j (a i) (a j)

/-- The partition function `Z(h, J) = ∑ a, exp(pottsScore h J a)`, summed over every
sequence `a`. -/
noncomputable def partitionFunction {L q : ℕ} (h : Fin L → Fin q → ℝ)
    (J : Fin L → Fin L → Fin q → Fin q → ℝ) : ℝ :=
  ∑ a : Fin L → Fin q, Real.exp (pottsScore h J a)

/-- The Potts probability `exp(pottsScore h J a) / Z(h, J)` of a sequence `a`. -/
noncomputable def pottsProbability {L q : ℕ} (h : Fin L → Fin q → ℝ)
    (J : Fin L → Fin L → Fin q → Fin q → ℝ) (a : Fin L → Fin q) : ℝ :=
  Real.exp (pottsScore h J a) / partitionFunction h J

/-- **Protein-family Potts model and context-dependent substitution effects.** For finite
sequences over a nonempty alphabet, positive normalized column frequencies define the profile
model. Its log probability is the sum of log frequencies. Arbitrary real single-site fields
and upper-triangular couplings define a normalized Potts model with positive partition function;
its log probability is its score minus the log partition function. Zero couplings with
log-frequency fields recover the profile probability and score.

Reversing a pair of sites swaps the residue arguments of its coupling. The log-probability
change for a single substitution equals the field change plus the coupling changes over all
other sites. Thus background residues enter through the coupling sum; this does not assert
that every background change alters the effect. The profile effect depends only on the old
and new residue at the substituted site, so it agrees between backgrounds sharing that residue.
Strict positivity of regularized frequencies permits real logarithms; their column sums are
one, and the alphabet of `q` symbols is nonempty. Only distinct-site interactions are counted.
As background, not part of the statement: the source sums couplings over `i ≤ j` (Eqs. 3 and
11) and its Eq. 4 over all `j`, and a diagonal interaction can be absorbed into a single-site
field. The source's alphabet has 20 amino acids and a gap, so `q = 21`.

Source: M. Figliuzzi, H. Jacquier, A. Schug, O. Tenaillon and M. Weigt,
"Coevolutionary landscape inference and the context-dependence of mutations in beta-lactamase
TEM-1", Molecular Biology and Evolution 33 (2016), 268–280, Eqs. 2–4 and 8–11,
https://doi.org/10.1093/molbev/msv211. -/
public theorem_wanted pottsModel_mutationEffects {L q : ℕ} [NeZero q]
    (f : Fin L → Fin q → ℝ) (hf : ∀ (i : Fin L) (x : Fin q), 0 < f i x)
    (hnorm : ∀ i : Fin L, ∑ x : Fin q, f i x = 1)
    (h : Fin L → Fin q → ℝ) (J : Fin L → Fin L → Fin q → Fin q → ℝ) :
    (∀ a : Fin L → Fin q,
      0 < profileProbability f a ∧
        Real.log (profileProbability f a) = profileScore f a) ∧
    (∑ a : Fin L → Fin q, profileProbability f a) = 1 ∧
    (∀ (i j : Fin L) (x y : Fin q), coupling J j i y x = coupling J i j x y) ∧
    0 < partitionFunction h J ∧
    (∀ a : Fin L → Fin q,
      0 < pottsProbability h J a ∧
        Real.log (pottsProbability h J a) =
          pottsScore h J a - Real.log (partitionFunction h J)) ∧
    (∑ a : Fin L → Fin q, pottsProbability h J a) = 1 ∧
    (∀ a : Fin L → Fin q,
      pottsProbability (fun i x => Real.log (f i x)) (fun _ _ _ _ => 0) a =
        profileProbability f a ∧
      pottsScore (fun i x => Real.log (f i x)) (fun _ _ _ _ => 0) a =
        profileScore f a) ∧
    (∀ (a : Fin L → Fin q) (i : Fin L) (b : Fin q),
      Real.log (pottsProbability h J (Function.update a i b)) -
          Real.log (pottsProbability h J a) =
        h i b - h i (a i) +
          ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
            (coupling J i j b (a j) - coupling J i j (a i) (a j))) ∧
    (∀ (a : Fin L → Fin q) (i : Fin L) (b : Fin q),
      Real.log (profileProbability f (Function.update a i b)) -
          Real.log (profileProbability f a) =
        Real.log (f i b) - Real.log (f i (a i))) ∧
    (∀ (a c : Fin L → Fin q) (i : Fin L) (b : Fin q), a i = c i →
      Real.log (profileProbability f (Function.update a i b)) -
          Real.log (profileProbability f a) =
        Real.log (profileProbability f (Function.update c i b)) -
          Real.log (profileProbability f c))

/-! ### Mean-field inference of Potts couplings from a reweighted alignment -/

/-- The weight of sequence `m` in the identity-threshold reweighting of the alignment `a`: the
inverse of the number of sequences, `m` included, that agree with `m` at a fraction at least `ϑ`
of the `L` positions, `w_m = (1 + ∑_{m' ≠ m} θ((1 - ϑ) L - d_{mm'}))⁻¹`, where `d_{mm'}` is the
Hamming distance, the number of mismatches. The step function `θ` is taken to be `1` at zero, so
that identity exactly `ϑ` counts; this convention is chosen here. The threshold `ϑ` is in `(0, 1)`
in the model, and the definition is total.

Source: M. Figliuzzi, H. Jacquier, A. Schug, O. Tenaillon and M. Weigt, "Coevolutionary landscape
inference and the context-dependence of mutations in beta-lactamase TEM-1", Molecular Biology and
Evolution 33 (2016), 268–280, Materials and Methods, "Details of Statistical Inference",
https://doi.org/10.1093/molbev/msv211, Eq. (12), which prints the step function on `d_{mm'} - ϑ L`
directly, with `θ` unspecified at zero and `d_{mm'}` the Manhattan distance (number of
mismatches); the identity-threshold form used here is that of F. Morcos et al., "Direct-coupling
analysis of residue coevolution captures native contacts across many protein families",
Proceedings of the National Academy of Sciences 108 (2011), E1293–E1301, Methods, Eq. (2), where
the weight is the inverse of the number of sequences with more than 80% sequence identity, the
sequence itself counted. -/
noncomputable def sequenceWeight {M L q : ℕ} (ϑ : ℝ) (a : Fin M → Fin L → Fin q)
    (m : Fin M) : ℝ :=
  open Classical in
  (1 + ((Finset.univ.filter fun m' =>
    m' ≠ m ∧ (hammingDist (a m) (a m') : ℝ) ≤ (1 - ϑ) * L).card : ℝ))⁻¹

/-- The effective number of sequences `M_eff = ∑_m w_m` of the reweighted alignment.

Source: M. Figliuzzi, H. Jacquier, A. Schug, O. Tenaillon and M. Weigt, "Coevolutionary landscape
inference and the context-dependence of mutations in beta-lactamase TEM-1", Molecular Biology and
Evolution 33 (2016), 268–280, Materials and Methods, "Details of Statistical Inference",
https://doi.org/10.1093/molbev/msv211, Eqs. (12)–(14), `M_eff = ∑_{m=1}^M w_m`. -/
noncomputable def effectiveSequences {M L q : ℕ} (ϑ : ℝ) (a : Fin M → Fin L → Fin q) : ℝ :=
  ∑ m, sequenceWeight ϑ a m

/-- The reweighted single-site frequency with pseudocount weight `l`: `f_i^l(x) = l / q + (1 - l)
/ M_eff ∑_m w_m δ(a^m_i, x)`.

Source: M. Figliuzzi, H. Jacquier, A. Schug, O. Tenaillon and M. Weigt, "Coevolutionary landscape
inference and the context-dependence of mutations in beta-lactamase TEM-1", Molecular Biology and
Evolution 33 (2016), 268–280, Materials and Methods, "Details of Statistical Inference",
https://doi.org/10.1093/molbev/msv211, Eq. (14). -/
noncomputable def siteFrequency {M L q : ℕ} (ϑ l : ℝ) (a : Fin M → Fin L → Fin q)
    (i : Fin L) (x : Fin q) : ℝ :=
  l / q + (1 - l) / effectiveSequences ϑ a *
    ∑ m, sequenceWeight ϑ a m * (if a m i = x then 1 else 0)

/-- The reweighted pair frequency with pseudocount weight `l`: `f_ij^l(x, y) = l / q² + (1 - l) /
M_eff ∑_m w_m δ(a^m_i, x) δ(a^m_j, y)`, for all sites `i`, `j`, equal ones included.

Source: M. Figliuzzi, H. Jacquier, A. Schug, O. Tenaillon and M. Weigt, "Coevolutionary landscape
inference and the context-dependence of mutations in beta-lactamase TEM-1", Molecular Biology and
Evolution 33 (2016), 268–280, Materials and Methods, "Details of Statistical Inference",
https://doi.org/10.1093/molbev/msv211, Eq. (13). -/
noncomputable def pairFrequency {M L q : ℕ} (ϑ l : ℝ) (a : Fin M → Fin L → Fin q)
    (i j : Fin L) (x y : Fin q) : ℝ :=
  l / (q : ℝ) ^ 2 + (1 - l) / effectiveSequences ϑ a *
    ∑ m, sequenceWeight ϑ a m * (if a m i = x ∧ a m j = y then 1 else 0)

/-- The connected correlation matrix `C_ij(x, y) = f_ij^l(x, y) - f_i^l(x) f_j^l(y)`, indexed by
the pairs (site, symbol) of the non-gap symbols, those different from `gap`; the matrix has `(q -
1) L` rows and columns and includes the diagonal blocks `i = j`. The pseudocount weight `l` is a
number in `[0, 1)` in the model.

Source: M. Figliuzzi, H. Jacquier, A. Schug, O. Tenaillon and M. Weigt, "Coevolutionary landscape
inference and the context-dependence of mutations in beta-lactamase TEM-1", Molecular Biology and
Evolution 33 (2016), 268–280, Materials and Methods, "Details of Statistical Inference",
https://doi.org/10.1093/molbev/msv211, Eq. (16) (`l = Λ₂`); F. Morcos, A. Pagnini, B. Lunt, A.
Bertolino, D. S. Marks, C. Sander, R. Zecchina, J. N. Onuchic, T. Hwa and M. Weigt,
"Direct-coupling analysis of residue coevolution captures native contacts across many protein
families", Proceedings of the National Academy of Sciences 108 (2011), E1293–E1301, Methods and
Eqs. (1)–(10); arXiv:1110.5223v1, Eq. (10). -/
noncomputable def connectedCorrelation {M L q : ℕ} (gap : Fin q) (ϑ l : ℝ)
    (a : Fin M → Fin L → Fin q) :
    Matrix {p : Fin L × Fin q // p.2 ≠ gap} {p : Fin L × Fin q // p.2 ≠ gap} ℝ :=
  Matrix.of fun u v =>
    pairFrequency ϑ l a u.1.1 v.1.1 u.1.2 v.1.2 -
      siteFrequency ϑ l a u.1.1 u.1.2 * siteFrequency ϑ l a v.1.1 v.1.2

/-- The mean-field couplings `φ_ij(x, y) = -[C⁻¹]_ij(x, y)` of distinct sites `i ≠ j`, with `C`
the connected correlation matrix of the alignment at pseudocount weight `l`; couplings that
involve the gap symbol are zero, and so is the coupling of a site with itself, `i = j`. The matrix
inverse is the zero matrix when `C` is singular.

Source: F. Morcos, A. Pagnini, B. Lunt, A. Bertolino, D. S. Marks, C. Sander, R. Zecchina, J. N.
Onuchic, T. Hwa and M. Weigt, "Direct-coupling analysis of residue coevolution captures native
contacts across many protein families", Proceedings of the National Academy of Sciences 108
(2011), E1293–E1301, Methods and Eqs. (1)–(10); arXiv:1110.5223v1, Eq. (9), `e_ij(A, B) =
-[C⁻¹]_ij(A, B)` for `i, j = 1, …, L` and `A, B = 1, …, q - 1`; M. Figliuzzi, H. Jacquier, A.
Schug, O. Tenaillon and M. Weigt, "Coevolutionary landscape inference and the context-dependence
of mutations in beta-lactamase TEM-1", Molecular Biology and Evolution 33 (2016), 268–280,
Materials and Methods, "Details of Statistical Inference", https://doi.org/10.1093/molbev/msv211,
Eqs. (15) and (16), which print `φ_ij = +[C⁻¹]_ij`, keep the diagonal blocks `i = j` and set
couplings with the gap to zero. The sign and the restriction to distinct sites are those of the
Potts model `P ∝ exp(∑ φ_i + ∑_{i<j} φ_ij)`; they are not the printed ones. -/
noncomputable def meanFieldCoupling {M L q : ℕ} (gap : Fin q) (ϑ l : ℝ)
    (a : Fin M → Fin L → Fin q) (i j : Fin L) (x y : Fin q) : ℝ :=
  open Classical in
  if h : i ≠ j ∧ x ≠ gap ∧ y ≠ gap then
    -((connectedCorrelation gap ϑ l a)⁻¹ ⟨(i, x), h.2.1⟩ ⟨(j, y), h.2.2⟩)
  else 0

/-- The mean-field fields `φ_i(x) = log (f_i^{Λ₁}(x) / f_i^{Λ₁}(gap)) - ∑_{j ≠ i} ∑_y φ_ij(x, y)
f_j^{Λ₁}(y)`, with the single-site frequencies at pseudocount weight `l₁` and the couplings
`meanFieldCoupling` at pseudocount weight `l₂`; the field of the gap symbol is zero. The logarithm
and the division are the totalized real ones, which matters when a frequency vanishes, as it can
for `l₁ = 0`.

Source: M. Figliuzzi, H. Jacquier, A. Schug, O. Tenaillon and M. Weigt, "Coevolutionary landscape
inference and the context-dependence of mutations in beta-lactamase TEM-1", Molecular Biology and
Evolution 33 (2016), 268–280, Materials and Methods, "Details of Statistical Inference",
https://doi.org/10.1093/molbev/msv211, Eq. (17) (`l₁ = Λ₁`, `l₂ = Λ₂`), which prints the sum over
all `j` including `i`, with its own couplings. The formula here is not quoted: it is the
mean-field equation `f_i(A) / f_i(gap) = exp{h_i(A) + ∑_{j ≠ i} ∑_B e_ij(A, B) f_j(B)}` of F.
Morcos, A. Pagnini, B. Lunt, A. Bertolino, D. S. Marks, C. Sander, R. Zecchina, J. N. Onuchic, T.
Hwa and M. Weigt, "Direct-coupling analysis of residue coevolution captures native contacts across
many protein families", Proceedings of the National Academy of Sciences 108 (2011), E1293–E1301,
Methods and Eqs. (1)–(10); arXiv:1110.5223v1, Eq. (8), solved for the field `h_i(A)` in the gauge
of the gap symbol. -/
noncomputable def meanFieldField {M L q : ℕ} (gap : Fin q) (ϑ l₁ l₂ : ℝ)
    (a : Fin M → Fin L → Fin q) (i : Fin L) (x : Fin q) : ℝ :=
  Real.log (siteFrequency ϑ l₁ a i x / siteFrequency ϑ l₁ a i gap) -
    ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), ∑ y,
      meanFieldCoupling gap ϑ l₂ a i j x y * siteFrequency ϑ l₁ a j y


end WantedExt.Biology.ProteinFamilyPottsWanted
