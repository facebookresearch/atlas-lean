/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Perfect transfer in the continuous-time adjacency walk

We use the convention `exp(itA)`. Transfer is a modulus-one matrix entry, not a time average.
The signs belong to eigenspaces rather than to individual vectors in a repeated eigenspace.
-/
namespace SimpleGraph.StateTransfer
open Matrix Finset Complex
open scoped Matrix BigOperators ComplexConjugate
variable {V : Type*} [Fintype V] [DecidableEq V]

private abbrev Mat (V : Type*) := Matrix V V ℝ

private abbrev CMat (V : Type*) := Matrix V V ℂ

/-- **Orthogonal spectral resolution.** The columns of `Q` are real orthonormal eigenvectors
of the matrix with eigenvalues given by `d`. Multiplicities are retained, and an ordering
of the distinct eigenvalues is not required.

Source: Coutinho, [*Spectrally extremal vertices, strong cospectrality and state transfer*,
arXiv:1501.04398v1 (2015), §2, p. 3](https://arxiv.org/pdf/1501.04398v1#page=3), spectral
resolution. -/
@[expose] public def Resolves (A Q : Matrix V V ℝ) (d : V → ℝ) :=
    Qᵀ * Q = 1 ∧ A = Q * diagonal d * Qᵀ

/-- **Adjacency has a real spectral resolution.** The spectral theorem supplies the data
needed in the criteria for every finite simple graph, without an eigenbasis assumption.

Source: Coutinho, arXiv:1501.04398v1 (2015), [§2, p. 3](https://arxiv.org/pdf/1501.04398v1#page=3).
-/
public theorem adjacency_resolves (G : SimpleGraph V) [DecidableRel G.Adj] : ∃ (Q :
    Matrix V V ℝ) (d : V → ℝ), Resolves (G.adjMatrix ℝ) Q d := by
  let h : (G.adjMatrix ℝ).IsHermitian := G.isSymm_adjMatrix
  exact ⟨h.eigenvectorUnitary.val, h.eigenvalues, h.eigenvectorUnitary.prop.1, h.spectral_theorem⟩

/-- **Continuous-time evolution.** The transition operator is the complex matrix exponential
of `itA`. Row `b`, column `a` is the amplitude for a walk launched at `a` to arrive at `b`.

Source: Coutinho, arXiv:1501.04398v1 (2015), [§1, pp.
1–2](https://arxiv.org/pdf/1501.04398v1#page=1). -/
@[expose] public noncomputable def evolution (A : Matrix V V ℝ) (t : ℝ) : Matrix V V ℂ :=
    NormedSpace.exp (((t : ℂ) * I) • A.map Complex.ofRealHom)

/-- **Perfect transfer at a specified time.** The modulus of the transition amplitude is
one. This convention permits any real evaluation time; minimum-time statements explicitly
require positive time and distinct vertices.

Source: Coutinho, arXiv:1501.04398v1 (2015), [§1, p. 2](https://arxiv.org/pdf/1501.04398v1#page=2).
-/
@[expose] public def AtTime (A : Matrix V V ℝ) (a b : V) (t : ℝ) := ‖evolution A t b a‖ = 1

/-- **Phase of an eigenvalue.** Evolution for time `t` on the eigenspace of `θ` acts by
the scalar `exp(itθ)`, of modulus one.

Source: Coutinho, arXiv:1501.04398v1 (2015), [§4, proof of Thm. 4.1, pp.
10–11](https://arxiv.org/pdf/1501.04398v1#page=10). -/
@[expose] public noncomputable def phase (t θ : ℝ) := Complex.exp (((t * θ : ℝ) : ℂ) * I)

private lemma phase_norm (t x : ℝ) : ‖phase t x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private abbrev cx (Q : Mat V) : CMat V := Q.map Complex.ofRealHom

private lemma leftC {A Q : Mat V} {d : V → ℝ} (h : Resolves A Q d) : (cx Q)ᵀ * cx Q = 1 := by
  have z := congrArg (Complex.ofRealHom.mapMatrix) h.1
  simpa only [cx, map_mul, map_one, RingHom.mapMatrix_apply, transpose_map] using z

private lemma rightC {A Q : Mat V} {d : V → ℝ} (h : Resolves A Q d) : cx Q * (cx Q)ᵀ = 1 :=
    mul_eq_one_comm.mp (leftC h)

/-- **Spectral expansion of the actual matrix exponential.** Conjugating the diagonal
matrix of eigenvalue phases by the real eigenbasis gives the transition operator, also
at repeated or zero eigenvalues.

Source: Coutinho, arXiv:1501.04398v1 (2015), [§2, p. 3 and §4, p.
10](https://arxiv.org/pdf/1501.04398v1#page=10). -/
public theorem evolution_eq {A Q : Matrix V V ℝ} {d : V → ℝ} (h : Resolves A Q d) (t : ℝ) :
    evolution A t = Q.map Complex.ofRealHom * diagonal (fun i => phase t (d i)) *
      (Q.map Complex.ofRealHom)ᵀ := by
  let C := cx Q; let z : ℂ := (t : ℂ) * I; let v (i : V) := z * (d i : ℂ)
  have mapA : cx A = C * diagonal (fun i => (d i : ℂ)) * Cᵀ := by
    have e := congrArg Complex.ofRealHom.mapMatrix h.2
    simp only [map_mul, RingHom.mapMatrix_apply] at e
    change A.map _ = _; rw [e, transpose_map, diagonal_map (map_zero _)]; rfl
  have arg : z • cx A = C * diagonal v * Cᵀ := by
    rw [mapA, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j; by_cases eq : i = j <;> simp [v, eq]
  have inv : C⁻¹ = Cᵀ := inv_eq_left_inv (leftC h)
  have unit : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_of_mul_isUnit_left (y :=
    Cᵀ.det) (by rw [← det_mul, show C * Cᵀ = 1 from rightC h, det_one]; exact isUnit_one))
  have ev : NormedSpace.exp v = fun i => phase t (d i) := by
    funext i; rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]; dsimp [phase, v, z]; congr 1; push_cast; ring
  change NormedSpace.exp (z • cx A) = _
  rw [arg, ← inv, Matrix.exp_conj _ _ unit, inv, Matrix.exp_diagonal, ev]

private lemma unitary_evolution {A Q : Mat V} {d : V → ℝ} (h : Resolves A Q d) (t : ℝ) :
    (evolution A t)ᴴ * (evolution A t) = 1 := by
  let C := cx Q; let D := diagonal (fun i => phase t (d i)); have realC : Cᴴ = Cᵀ := by
    ext; simp [C, cx]
  have realT : Cᵀᴴ = C := by ext; simp [C, cx]
  have diagonalU : Dᴴ * D = 1 := by
    change (diagonal _)ᴴ * diagonal _ = 1
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    change conj (phase t (d i)) * phase t (d i) = 1; rw [Complex.conj_mul']; simp [phase_norm]
  rw [evolution_eq h]
  change (C * D * Cᵀ)ᴴ * (C * D * Cᵀ) = _
  rw [conjTranspose_mul, conjTranspose_mul, realT, realC]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Cᵀ C, leftC h, Matrix.one_mul, ← Matrix.mul_assoc Dᴴ D, diagonalU,
    Matrix.one_mul, rightC h]

private lemma amplitude {U : CMat V} (unit : Uᴴ * U = 1) (a b : V) : ‖U b a‖ = 1 ↔ ∃ γ :
    ℂ, ‖γ‖ = 1 ∧ U *ᵥ Pi.single a 1 = γ • Pi.single b 1 := by
  have col : (∑ i, ‖U i a‖ ^ 2) = 1 := by
    have z := congrFun (congrFun unit a) a
    simp only [Matrix.mul_apply, conjTranspose_apply, one_apply_eq] at z
    apply Complex.ofReal_injective
    push_cast; change (∑ j, conj (U j a) * U j a) = 1 at z; simpa only [Complex.conj_mul'] using z
  constructor
  · intro m
    refine ⟨U b a, m, ?_⟩
    have sum := Finset.add_sum_erase univ (fun i => ‖U i a‖ ^ 2) (mem_univ b); rw [col, m] at sum
    have zero := (sum_eq_zero_iff_of_nonneg (fun i
      (_ : i ∈ univ.erase b) => sq_nonneg ‖U i a‖)).mp (by linarith : (∑ i ∈ univ.erase b,
        ‖U i a‖ ^ 2) = 0)
    funext j; by_cases e : j = b
    · subst j; simp
    · have h := zero j (mem_erase.mpr ⟨e, mem_univ _⟩)
      have no : U j a = 0 := norm_eq_zero.mp (by nlinarith); simp [Pi.single_eq_of_ne e, no]
  · rintro ⟨γ, m, e⟩
    have z := congrFun e b; simpa using (by simpa using congrArg norm z : ‖U b a‖ = ‖γ‖).trans m

private lemma coord_iff {A Q : Mat V} {d : V → ℝ} (h : Resolves A Q d) (a b : V) (t : ℝ) :
    AtTime A a b t ↔ ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ i, phase t (d i) * (Q a i : ℂ) = γ * (Q b i : ℂ) := by
  rw [AtTime, amplitude (unitary_evolution h t), evolution_eq h]
  apply exists_congr; intro γ; apply and_congr_right; intro _
  let C := cx Q
  let D := diagonal (fun i => phase t (d i))
  let ea : V → ℂ := Pi.single a 1; let eb : V → ℂ := Pi.single b 1
  change (C * D * Cᵀ) *ᵥ ea = γ • eb ↔ _
  have split : (C * D * Cᵀ) *ᵥ ea = C *ᵥ (D *ᵥ (Cᵀ *ᵥ ea)) := by
    rw [mulVec_mulVec, mulVec_mulVec]
  rw [split]; constructor
  · intro col
    have hit := congrArg (fun x => Cᵀ *ᵥ x) col
    change Cᵀ *ᵥ (C *ᵥ (D *ᵥ (Cᵀ *ᵥ ea))) = Cᵀ *ᵥ (γ • eb) at hit
    rw [mulVec_mulVec _ Cᵀ C, (show Cᵀ * C = 1 from leftC h), one_mulVec, mulVec_smul] at hit
    intro i; have zi := congrFun hit i; simpa [D, ea, eb, C, cx, mulVec_diagonal] using zi
  · intro m; have eq : D *ᵥ (Cᵀ *ᵥ ea) = γ • (Cᵀ *ᵥ eb) := by
      funext i; simpa [D, ea, eb, C, cx, mulVec_diagonal] using m i
    rw [eq, mulVec_smul, mulVec_mulVec, rightC h, one_mulVec]

/-- **Vertex projection onto one eigenspace.** Keep all eigenbasis coordinates belonging
to `θ` and return the resulting vector in vertex coordinates. A repeated eigenvalue is one
space; its basis vectors are not independent choices of transfer signs.

Source: Coutinho, arXiv:1501.04398v1 (2015), [§2, p. 3](https://arxiv.org/pdf/1501.04398v1#page=3).
-/
@[expose] public noncomputable def projection (Q : Matrix V V ℝ) (d : V → ℝ) (θ : ℝ) (a : V) :
    V → ℝ := Q *ᵥ (fun i => if d i = θ then Q a i else 0)

/-- **Supported eigenvalues of a vertex.** Take the distinct eigenvalues at which some
coordinate of the vertex in the given eigenbasis is nonzero. Equivalently its full projection
there is nonzero.

Source: Coutinho, arXiv:1501.04398v1 (2015), [§2, p. 3](https://arxiv.org/pdf/1501.04398v1#page=3),
eigenvalue support. -/
@[expose] public noncomputable def support (Q : Matrix V V ℝ) (d : V → ℝ) (a : V) : Finset ℝ :=
    (univ.filter (fun i => Q a i ≠ 0)).image d

omit [DecidableEq V] in
private lemma mem_sup {Q : Mat V} {d : V → ℝ} {a : V} {x : ℝ} :
    x ∈ support Q d a ↔ ∃ i, d i = x ∧ Q a i ≠ 0 := by
  simp [support]; grind

/-- **Support is detected by the whole vertex projection.** Membership does not mean
nonzero overlap with every individual eigenvector of the eigenspace.

Source: Coutinho, arXiv:1501.04398v1 (2015), [§2, p. 3](https://arxiv.org/pdf/1501.04398v1#page=3).
-/
public theorem mem_support_iff {A Q : Matrix V V ℝ} {d : V → ℝ} (h : Resolves A Q d) (θ : ℝ) (a :
    V) : θ ∈ support Q d a ↔ projection Q d θ a ≠ 0 := by
  rw [mem_sup]; constructor
  · rintro ⟨i, e, n⟩ zero
    have kill := congrArg (fun v => Qᵀ *ᵥ v) zero
    simp only [projection, mulVec_mulVec, h.1, one_mulVec, mulVec_zero] at kill
    have val := congrFun kill i; simp [e, n] at val
  · contrapose!
    intro no; unfold projection; have z : (fun i => if d i = θ then Q a i else 0) = 0 := by
      funext i; split <;> simp_all
    rw [z, mulVec_zero]

/-- **Real sign attached to a spectral block.** False represents agreement (`+1`), true
represents opposition (`−1`). The sign on an unsupported eigenspace is immaterial.

Source: Coutinho, arXiv:1501.04398v1 (2015), [§2, p. 3](https://arxiv.org/pdf/1501.04398v1#page=3).
-/
@[expose] public def sign (b : Bool) : ℝ := if b then - 1 else 1

/-- **Strong cospectrality with a specified choice of signs.** The entire projected unit
vectors agree or are negatives at each distinct eigenvalue, in contrast to equality only of
their lengths for ordinary cospectral vertices.

Source: Coutinho, arXiv:1501.04398v1 (2015), [§2, p. 3 and Lemma 2.5, p.
5](https://arxiv.org/pdf/1501.04398v1#page=3). -/
@[expose] public def Signed (Q : Matrix V V ℝ) (d : V → ℝ) (a b : V) (minus : ℝ → Bool) :=
    ∀ θ, projection Q d θ b = sign (minus θ) • projection Q d θ a
/-- **Check eigenspace signs in a resolving basis.** The sign of each eigenvalue must
hold in every coordinate of its eigenspace. Choosing a separate sign per basis vector
would not be strong cospectrality when eigenvalues repeat.

Source: Coutinho, arXiv:1501.04398v1 (2015), [§2, p. 3](https://arxiv.org/pdf/1501.04398v1#page=3).
-/
public theorem signed_iff_coordinates {A Q : Matrix V V ℝ} {d : V → ℝ} (h : Resolves A Q d)
    {a b : V} {s : ℝ → Bool} : Signed Q d a b s ↔ ∀ i, Q b i = sign (s (d i)) * Q a i := by
  constructor
  · intro m i
    have e := congrArg (fun v => Qᵀ *ᵥ v) (m (d i))
    simp only [projection, mulVec_smul, mulVec_mulVec, h.1, one_mulVec] at e
    simpa using congrFun e i
  · intro m θ
    unfold projection; rw [← mulVec_smul]; congr 1; funext i; by_cases e : d i = θ <;> simp [e, m i]

private lemma coord_sign {p γ : ℂ} {x y : ℝ} (np : ‖p‖ = 1) (ng : ‖γ‖ = 1) (e : p * x = γ * y) :
    y = x ∨ y= -x := by
  have v := congrArg norm e
  simp only [norm_mul, np, ng, one_mul, Complex.norm_real, Real.norm_eq_abs] at v
  exact abs_eq_abs.mp v.symm

private lemma matched_phase {p γ : ℂ} {x y : ℝ} (np : ‖p‖ = 1) (ng : ‖γ‖ = 1) (e : p * x = γ * y)
    (nz : x ≠ 0) : p = γ ∨ p= -γ := by
  rcases coord_sign np ng e with rfl | rfl
  · exact Or.inl (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr nz) e)
  · right
    apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr nz); push_cast at e; linear_combination e

/-- **Fixed-time spectral phase criterion for perfect state transfer.** An amplitude has
modulus one exactly when the vertices are strongly cospectral and all supported eigenvalues
acquire their prescribed signs with one common unit phase. Unsupported eigenvalues impose
no phase condition. The same sign must work throughout each repeated eigenspace.

Source: Coutinho, arXiv:1501.04398v1 (2015), [§1–2, pp. 1–3, Lemma 2.5 and the phase argument on pp.
10–11](https://arxiv.org/pdf/1501.04398v1#page=10); Coutinho–Godsil–Guo–Vanhove, arXiv:1401.1745v1
(2014), [§2, pp. 3–4](https://arxiv.org/pdf/1401.1745v1#page=3), spectral expansion. -/
public theorem transfer_iff_phase {A Q : Matrix V V ℝ} {d : V → ℝ} (h : Resolves A Q d) (a b :
    V) (t : ℝ) :
    AtTime A a b t ↔ ∃ (s : ℝ → Bool) (γ : ℂ), Signed Q d a b s ∧ ‖γ‖ = 1 ∧
      ∀ θ ∈ support Q d a, phase t θ = γ * (sign (s θ) : ℝ) := by
  classical
  rw [coord_iff h]; constructor
  · rintro ⟨γ, norm, e⟩
    let s (θ : ℝ) := decide (phase t θ ≠ γ)
    have non : γ ≠ 0 := norm_ne_zero_iff.mp (by rw [norm]; norm_num)
    have neg : -γ ≠ γ := fun z => non (by linear_combination - (1 / 2 : ℂ) * z)
    -- On a supported block, reality and equal norms force the two phases to agree up to sign.
    have matchP (θ : ℝ) (sup : θ ∈ support Q d a) : phase t θ = γ * (sign (s θ) : ℝ) := by
      obtain ⟨i, rfl, nz⟩ := mem_sup.mp sup
      rcases matched_phase (phase_norm ..) norm (e i) nz with eq | eq <;> simp [s, sign, eq, neg]
    refine ⟨s, γ, (signed_iff_coordinates h).mpr ?_, norm, matchP⟩; intro i; by_cases nz : Q a i = 0
    · have z := e i; rw [nz] at z; simp [non] at z; simp [nz, z]
    · have z := e i
      rw [matchP _ (mem_sup.mpr ⟨i, rfl, nz⟩)] at z
      apply Complex.ofReal_injective; push_cast; apply mul_left_cancel₀ non; linear_combination - z
  · rintro ⟨s, γ, sc, norm, p⟩
    refine ⟨γ, norm, ?_⟩
    intro i; rw [(signed_iff_coordinates h).mp sc i, Complex.ofReal_mul]; by_cases z : Q a i = 0
    · simp [z]
    · rw [p _ (mem_sup.mpr ⟨i, rfl, z⟩)]; ring
/-- **Phase matching with known strong-cospectral signs.** Once eigenspace agreement or
opposition is known, only the common phase on the source support remains to be tested.

Source: Coutinho, arXiv:1501.04398v1 (2015), [phase comparison, §4, pp.
10–11](https://arxiv.org/pdf/1501.04398v1#page=11). -/
public theorem transfer_iff_given_signs {A Q : Matrix V V ℝ} {d : V → ℝ} (h : Resolves A Q d)
    {a b : V} {s : ℝ → Bool} (sc : Signed Q d a b s) (t : ℝ) : AtTime A a b t ↔ ∃ γ : ℂ, ‖γ‖ = 1 ∧
      ∀ θ ∈ support Q d a, phase t θ = γ * (sign (s θ) : ℝ) := by
  rw [transfer_iff_phase h]; constructor
  · rintro ⟨r, γ, rc, n, p⟩; refine ⟨γ, n, ?_⟩; intro θ sup; obtain ⟨i, rfl, nz⟩ := mem_sup.mp sup
    have eq := ((signed_iff_coordinates h).mp rc i).symm.trans ((signed_iff_coordinates h).mp sc i)
    rw [← mul_right_cancel₀ nz eq]; exact p _ sup
  · rintro ⟨γ, n, p⟩; exact ⟨s, γ, sc, n, p⟩

private lemma phase_sub (t x y : ℝ) : phase t (x - y) = phase t x / phase t y := by
  unfold phase; rw [← Complex.exp_sub]; congr 1; push_cast; ring

private lemma phase_ne (t x : ℝ) : phase t x ≠ 0 := Complex.exp_ne_zero _

private lemma phase_lattice (t x : ℝ) (b : Bool) : phase t x = (sign b : ℝ) ↔ ∃ l : ℤ, t * x =
    (l : ℝ) * Real.pi ∧ (Odd l ↔ b = true) := by
  constructor
  · intro h; cases b with
    | false =>
      have e : Complex.exp (((t * x : ℝ) : ℂ) * I) = 1 := by simpa [phase, sign] using h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp e; have im := congrArg Complex.im hn
      refine ⟨2 * n, ?_, by simp⟩; simp at im; push_cast; linarith
    | true =>
      have e : Complex.exp (((t * x : ℝ) : ℂ) * I) = Complex.exp ((Real.pi : ℂ) * I) := by
        simpa [phase, sign, Complex.exp_pi_mul_I] using h
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp e; have im := congrArg Complex.im hn
      refine ⟨2 * n + 1, ?_, by simp⟩; simp at im; push_cast; linarith
  · rintro ⟨l, eq, odd⟩
    unfold phase
    rw [eq]
    push_cast
    rw [mul_assoc, Complex.exp_int_mul, Complex.exp_pi_mul_I, neg_one_zpow_eq_ite]
    cases b <;> simp_all [sign, Int.not_even_iff_odd]

private lemma gcd_integer {J : Type*} (S : Finset J) (f : J → ℕ) (u : ℝ) (int : ∀ i ∈ S, ∃ k :
    ℤ, u * f i = k) : ∃ k : ℤ, u * (S.gcd f) = k := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i S no ih =>
    obtain ⟨z, one⟩ := int i (mem_insert_self ..)
    obtain ⟨w, rest⟩ := ih (fun j m => int j (mem_insert_of_mem m))
    let a := f i; let b := S.gcd f
    have bez : (a.gcd b : ℝ) = (a : ℝ) * (a.gcdA b : ℤ) + (b : ℝ) * (a.gcdB b : ℤ) := by
      exact_mod_cast Nat.gcd_eq_gcd_ab a b
    refine ⟨z * a.gcdA b + w * a.gcdB b, ?_⟩
    rw [gcd_insert]
    change u * (a.gcd b : ℝ) = _
    rw [bez]
    push_cast
    change u * (a : ℝ) = _ at one
    change u * (b : ℝ) = _ at rest; linear_combination (a.gcdA b : ℝ) * one + (a.gcdB b : ℝ) * rest

private lemma integral_phases {J : Type*} (S : Finset J) (f : J → ℤ) (minus : J → Bool) (t : ℝ)
    (opposite : ∃ i ∈ S, minus i = true) (pos : 0 < S.gcd (fun i => (f i).natAbs)) :
    let g := S.gcd (fun i => (f i).natAbs)
    (∀ i ∈ S, phase t (f i) = (sign (minus i) : ℝ)) ↔ (∀ i ∈ S, Odd (f i / (g : ℤ)) ↔ minus i =
      true) ∧
      ∃ m : ℤ, Odd m ∧ t = (m : ℝ) * Real.pi / g := by
  let g := S.gcd (fun i => (f i).natAbs); have nz : (g : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  have factor {i : J} (hi : i ∈ S) : (g : ℤ) * (f i / (g : ℤ)) = f i :=
    Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Finset.gcd_dvd hi))
  have scaled {m : ℤ} (eq : t = (m : ℝ) * Real.pi / g) {i : J} (hi : i ∈ S) : t * (f i : ℝ) =
    ((m * (f i / (g : ℤ)) : ℤ) : ℝ) * Real.pi := by
    have fac : (g : ℝ) * ((f i / (g : ℤ) : ℤ) : ℝ) = f i := by exact_mod_cast factor hi
    rw [eq]; push_cast; field_simp [nz]; linear_combination (m : ℝ) * fac.symm
  constructor
  · intro ph; have q (i : J) (m : i ∈ S) := (phase_lattice t (f i) (minus i)).mp (ph i m)
    have num (i : J) (m : i ∈ S) : ∃ l : ℤ, (t / Real.pi) * (f i).natAbs = l := by
      obtain ⟨k, e, _⟩ := q i m; have frac : (t / Real.pi) * (f i : ℝ) = k := by
        field_simp; linarith
      rcases Int.natAbs_eq (f i) with pos | neg
      · have lift := congrArg (fun z : ℤ => (z : ℝ)) pos
        simp only [Int.cast_natCast] at lift; exact ⟨k, by rwa [← lift]⟩
      · have lift := congrArg (fun z : ℤ => (z : ℝ)) neg
        simp only [Int.cast_neg, Int.cast_natCast] at lift
        rw [lift, mul_neg] at frac; exact ⟨-k, by rw [Int.cast_neg]; linarith⟩
    -- Bézout turns integrality for every gap into integrality for their gcd.
    obtain ⟨m, mg⟩ := gcd_integer S _ (t / Real.pi) num; change (t / Real.pi) * (g : ℝ) = m at mg
    have eq : t = (m : ℝ) * Real.pi / g := by apply (eq_div_iff nz).mpr; field_simp at mg; linarith
    have test (i : J) (mem : i ∈ S) : Odd (m * (f i / (g : ℤ))) ↔ minus i = true := by
      obtain ⟨k, e, odd⟩ := q i mem; have ident : k = m * (f i / (g : ℤ)) := by
        exact_mod_cast (mul_right_cancel₀ Real.pi_ne_zero (e.symm.trans (scaled eq mem)))
      simpa only [← ident] using odd
    obtain ⟨j, live, neg⟩ := opposite; have odd := (Int.odd_mul.mp ((test j live).mpr neg)).1
    exact ⟨fun i mem => by simpa [Int.odd_mul, odd] using test i mem, m, odd, eq⟩
  · rintro ⟨test, m, odd, eq⟩ i mem
    apply (phase_lattice ..).mpr
    exact ⟨_, scaled eq mem, by simpa [Int.odd_mul, odd] using test i mem⟩

private noncomputable def live (Q : Mat V) (a : V) := univ.filter (fun i => Q a i ≠ 0)

omit [DecidableEq V] in
private lemma mem_live {Q : Mat V} {a i : V} : i ∈ live Q a ↔ Q a i ≠ 0 := by simp [live]

private lemma opposite_sign {A Q : Mat V} {d : V → ℝ} (h : Resolves A Q d) {a b : V} (ne :
    a ≠ b) {s : ℝ → Bool} (sc : Signed Q d a b s) (i₀ : V) : ∃ i ∈ live Q a, (s (d i) != s
      (d i₀)) = true := by
  classical
  by_contra! none
  have row : Q b = sign (s (d i₀)) • Q a := by
    funext i
    change Q b i = _ * Q a i; rw [(signed_iff_coordinates h).mp sc]; by_cases nz : Q a i = 0
    · simp [nz]
    have eq : s (d i) = s (d i₀) := by simpa using none i (mem_live.mpr nz)
    rw [eq]
  have base (v : V) : Q *ᵥ Q v = Pi.single v 1 := by
    have eq : Qᵀ *ᵥ Pi.single v 1 = Q v := by funext j; simp
    rw [← eq, mulVec_mulVec, mul_eq_one_comm.mp h.1, one_mulVec]
  have e := congrArg (fun x => Q *ᵥ x) row
  simp only [mulVec_smul, base] at e
  have val := congrFun e b; simp [Pi.single_eq_of_ne (Ne.symm ne)] at val

private lemma relative (p q : ℂ) (nq : q ≠ 0) (b r : Bool) : p / q = (sign (b != r) : ℝ) ↔ p = q *
    (sign r : ℝ) * (sign b : ℝ) := by
  cases b <;> cases r <;> simp [sign, div_eq_iff nq]

/-- **Gcd of integral supported gaps.** Supply an integer value `z i` for each eigenbasis
index, and a supported reference index `i₀`. Only indices on which the source vertex has
nonzero coordinate enter the gcd; either sign of each gap is allowed.

Source: Coutinho, Godsil, Guo and Vanhove, [*Perfect state transfer on distance-regular graphs and
association schemes*, arXiv:1401.1745v1 (2014), Thm. 4.3 and proof, pp.
9–10](https://arxiv.org/pdf/1401.1745v1#page=9), gcd of gaps; here restricted to the vertex support.
-/
@[expose] public noncomputable def gapGcd (Q : Matrix V V ℝ) (a : V) (z : V → ℤ) (i₀ : V) : ℕ :=
    (univ.filter (fun i => Q a i ≠ 0)).gcd (fun i => (z i - z i₀).natAbs)

/-- **Integral-support parity test.** Relative to the reference eigenspace, the normalized
gap must be odd exactly on the opposite-sign spaces, and even on spaces of the same sign.
Neither a specific ordering of the eigenvalues nor positivity of the signed gaps is needed.

Source: Coutinho–Godsil–Guo–Vanhove, arXiv:1401.1745v1 (2014), [Thm. 4.3, pp.
9–10](https://arxiv.org/pdf/1401.1745v1#page=9); compare Coutinho, arXiv:1501.04398v1 (2015), [Thm.
4.1, pp. 10–11](https://arxiv.org/pdf/1501.04398v1#page=10), parity of the phase gaps. -/
@[expose] public def GapParity (Q : Matrix V V ℝ) (d : V → ℝ) (a : V) (z : V → ℤ) (i₀ : V) (s :
    ℝ → Bool) : Prop := ∀ i, Q a i ≠ 0 → (Odd ((z i - z i₀) / (gapGcd Q a z i₀ : ℤ)) ↔
      s (d i) ≠ s (d i₀))

private lemma gcd_pos {A Q : Mat V} {d : V → ℝ} (h : Resolves A Q d) {a b : V} (ne : a ≠ b) {s :
    ℝ → Bool} (sc : Signed Q d a b s) {z : V → ℤ} (ints : ∀ i, Q a i ≠ 0 → d i =
      (z i : ℝ)) {i₀ : V} (base : Q a i₀ ≠ 0) : 0 < gapGcd Q a z i₀ := by
  obtain ⟨i, mem, op⟩ := opposite_sign h ne sc i₀
  by_contra! bad; have zero := Nat.eq_zero_of_le_zero bad
  have dvd : gapGcd Q a z i₀ ∣ (z i - z i₀).natAbs := Finset.gcd_dvd mem
  rw [zero, zero_dvd_iff, Int.natAbs_eq_zero, sub_eq_zero] at dvd
  simp [ints i (mem_live.mp mem), ints i₀ base, dvd] at op

/-- **Integral support: the complete set of transfer times.** For distinct strongly
cospectral vertices with integer eigenvalues on the source support, transfer occurs exactly
when the normalized gap parities fit the eigenspace signs and time is an odd integer
multiple of `π/g`. The ambient graph need not have an integral spectrum. No quadratic
classification is asserted for nonintegral support.

Source: Coutinho–Godsil–Guo–Vanhove, arXiv:1401.1745v1 (2014), [Thm. 4.3 and proof, pp.
9–10](https://arxiv.org/pdf/1401.1745v1#page=9), integral association-scheme case; the proof here
applies the phase argument on arbitrary vertex support. -/
public theorem integral_transfer_iff {A Q : Matrix V V ℝ} {d : V → ℝ} (h : Resolves A Q d) {a b :
    V} (ne : a ≠ b) {s : ℝ → Bool} (sc : Signed Q d a b s) (z : V → ℤ) (ints : ∀ i, Q a i ≠ 0 →
      d i = (z i : ℝ)) (i₀ : V) (base : Q a i₀ ≠ 0) (t : ℝ) :
    AtTime A a b t ↔ GapParity Q d a z i₀ s ∧ ∃ m : ℤ, Odd m ∧ t =
      (m : ℝ) * Real.pi / (gapGcd Q a z i₀) := by
  let S := live Q a; let f (i : V) := z i - z i₀; let diff (i : V) := s (d i) != s (d i₀)
  have phaseEq (i : V) (m : i ∈ S) : phase t (f i) = phase t (d i) / phase t (d i₀) := by
    rw [← phase_sub, ints i (mem_live.mp m), ints i₀ base]; simp [f]
  have rel : AtTime A a b t ↔ ∀ i ∈ S, phase t (f i) = (sign (diff i) : ℝ) := by
    rw [transfer_iff_given_signs h sc]; constructor
    · rintro ⟨γ, _, p⟩ i m; rw [phaseEq i m]; apply (relative _ _ (phase_ne t (d i₀)) _ _).mpr
      rw [p _ (mem_sup.mpr ⟨i, rfl, mem_live.mp m⟩), p _ (mem_sup.mpr ⟨i₀, rfl, base⟩)]
      cases sr : s (d i₀) <;> simp [sign]
    · intro p; refine ⟨phase t (d i₀) * (sign (s (d i₀)) : ℝ), ?_, ?_⟩
      · cases e : s (d i₀) <;> simp [sign, phase_norm]
      · intro θ mem
        obtain ⟨i, rfl, nz⟩ := mem_sup.mp mem
        apply (relative _ _ (phase_ne t (d i₀)) _ _).mp
        rw [← phaseEq i (mem_live.mpr nz)]; exact p i (mem_live.mpr nz)
  rw [rel]
  have zt := integral_phases S f diff t (opposite_sign h ne sc i₀) (gcd_pos h ne sc ints base)
  simpa only [S, f, diff, live, gapGcd, GapParity, mem_filter, mem_univ, true_and,
    bne_iff_ne] using zt

/-- **Earliest positive transfer for integral support.** When the parity test succeeds,
`π/g` is attained and no smaller positive time attains perfect transfer. A nonpositive time
or a repeated label need not satisfy such a minimum-time statement.

Source: Coutinho–Godsil–Guo–Vanhove, arXiv:1401.1745v1 (2014), [Thm. 4.3, pp.
9–10](https://arxiv.org/pdf/1401.1745v1#page=10); vertex-support version of the minimum-time
conclusion. -/
public theorem first_integral_time {A Q : Matrix V V ℝ} {d : V → ℝ} (h : Resolves A Q d) {a b :
    V} (ne : a ≠ b) {s : ℝ → Bool} (sc : Signed Q d a b s) (z : V → ℤ) (ints : ∀ i, Q a i ≠ 0 →
      d i = (z i : ℝ)) (i₀ : V) (base : Q a i₀ ≠ 0) (pass : GapParity Q d a z i₀ s) :
    IsLeast {t : ℝ | 0 < t ∧ AtTime A a b t} (Real.pi / (gapGcd Q a z i₀)) := by
  have test := integral_transfer_iff h ne sc z ints i₀ base
  have g : (0 : ℝ) < gapGcd Q a z i₀ := by
    exact_mod_cast gcd_pos h ne sc ints base
  have pos := div_pos Real.pi_pos g
  refine ⟨⟨pos, (test _).mpr ⟨pass, 1, by decide, by simp⟩⟩, ?_⟩
  rintro t ⟨pt, hit⟩; obtain ⟨_, m, _, eq⟩ := (test _).mp hit
  rw [eq, mul_div_assoc] at pt ⊢
  have mp : (0 : ℝ) < m := pos_of_mul_pos_left pt pos.le; have mt : (0 : ℤ) < m := by
    exact_mod_cast mp
  have int : 1 ≤ m := by omega
  exact le_mul_of_one_le_left pos.le (by exact_mod_cast int)

/-- **Existence test on integral support.** For distinct vertices, some positive transfer
time exists exactly when a single choice of strong-cospectral signs passes the normalized
gap-parity test. The input integers need agree with the spectrum only on the source support.

Source: Coutinho–Godsil–Guo–Vanhove, arXiv:1401.1745v1 (2014), [Thm. 4.3, pp.
9–10](https://arxiv.org/pdf/1401.1745v1#page=9), gcd/parity rule; the support-local statement
follows here from the fixed-time criterion. -/
public theorem exists_integral_transfer_iff {A Q : Matrix V V ℝ} {d : V → ℝ} (h :
    Resolves A Q d) {a b : V} (ne : a ≠ b) (z : V → ℤ) (ints : ∀ i, Q a i ≠ 0 → d i =
      (z i : ℝ)) (i₀ : V) (base : Q a i₀ ≠ 0) :
    (∃ t : ℝ, 0 < t ∧ AtTime A a b t) ↔ ∃ s : ℝ → Bool, Signed Q d a b s ∧
      GapParity Q d a z i₀ s := by
  constructor
  · rintro ⟨t, _, hit⟩; obtain ⟨s, _, sc, _, _⟩ := (transfer_iff_phase h a b t).mp hit
    exact ⟨s, sc, ((integral_transfer_iff h ne sc z ints i₀ base t).mp hit).1⟩
  · rintro ⟨s, sc, pass⟩; exact ⟨_, (first_integral_time h ne sc z ints i₀ base pass).1⟩

/-- **Basis-free graph application.** Perfect transfer in the adjacency exponential is
equivalent to the existence of an orthonormal spectral resolution and a consistent supported
sign/phase assignment. The fixed-resolution criterion lets one use any proposed resolution.

Source: Coutinho, arXiv:1501.04398v1 (2015), [§1–2, pp. 1–3 and phase argument, p.
11](https://arxiv.org/pdf/1501.04398v1#page=11). -/
public theorem adjacency_iff (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) (t : ℝ) :
    AtTime (G.adjMatrix ℝ) a b t ↔ ∃ (Q : Matrix V V ℝ) (d : V → ℝ) (s : ℝ →
      Bool) (γ : ℂ), Resolves (G.adjMatrix ℝ) Q d ∧ Signed Q d a b s ∧ ‖γ‖ = 1 ∧
        ∀ θ ∈ support Q d a, phase t θ = γ * (sign (s θ) : ℝ) := by
  constructor
  · intro hit
    obtain ⟨Q, d, h⟩ := adjacency_resolves G
    obtain ⟨s, γ, sc, n, p⟩ := (transfer_iff_phase h a b t).mp hit; exact ⟨Q, d, s, γ, h, sc, n, p⟩
  · rintro ⟨Q, d, s, γ, h, sc, n, p⟩; exact (transfer_iff_phase h a b t).mpr ⟨s, γ, sc, n, p⟩

private lemma eigen_coords {A Q : Mat V} {d : V → ℝ} (h : Resolves A Q d) {w : V → ℝ} {θ : ℝ}
    (ew : A *ᵥ w = θ • w) (i : V) (off : d i ≠ θ) : (Qᵀ *ᵥ w) i = 0 := by
  have eq := congrArg (fun x => Qᵀ *ᵥ x) ew; change Qᵀ *ᵥ (A *ᵥ w) = Qᵀ *ᵥ (θ • w) at eq
  rw [h.2, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ Qᵀ Q, h.1, one_mulVec,
    mulVec_smul] at eq
  have z := congrFun eq i
  rw [mulVec_diagonal] at z
  change d i * _ = θ * _ at z
  exact (mul_eq_zero.mp (show (d i - θ) * (Qᵀ *ᵥ w) i =
    0 by linear_combination z)).resolve_left (sub_ne_zero.mpr off)

private lemma projected_eigen {A Q : Mat V} {d : V → ℝ} (h : Resolves A Q d) (θ : ℝ) (a : V) :
    A *ᵥ projection Q d θ a = θ • projection Q d θ a := by
  let m (i : V) := if d i = θ then Q a i else 0
  have same : diagonal d *ᵥ m = θ • m := by
    funext i; by_cases eq : d i = θ <;> simp [m, mulVec_diagonal, eq]
  change A *ᵥ (Q *ᵥ m) = θ • (Q *ᵥ m)
  rw [h.2, mulVec_mulVec, Matrix.mul_assoc _ Qᵀ Q, h.1, Matrix.mul_one, ← mulVec_mulVec, same,
    mulVec_smul]

private lemma proj_dot {A Q : Mat V} {d : V → ℝ} (h : Resolves A Q d) (a : V) {θ : ℝ} {w :
    V → ℝ} (ew : A *ᵥ w = θ • w) : projection Q d θ a ⬝ᵥ w = w a := by
  let y := Qᵀ *ᵥ w; have whole : Q *ᵥ y = w := by
    rw [mulVec_mulVec, mul_eq_one_comm.mp h.1, one_mulVec]
  rw [dotProduct_comm, projection, dotProduct_mulVec, ← mulVec_transpose]; change y ⬝ᵥ _ = w a
  rw [← whole]
  change (∑ i, y i * (if d i = θ then Q a i else 0)) = ∑ i, Q a i * y i
  apply sum_congr rfl; intro i _; by_cases eq : d i = θ
  · simp [eq, mul_comm]
  · have z : y i = 0 := eigen_coords h ew i eq; simp [eq, z]

/-- **Eigenspace projection is independent of the resolving basis.** Even when the
eigenvalue is repeated, the vertex vector projected onto its full eigenspace is intrinsic.
Changing the eigenbasis can change individual coordinates, but not this vector.

Source: Coutinho, arXiv:1501.04398v1 (2015), [§2, p. 3](https://arxiv.org/pdf/1501.04398v1#page=3),
spectral idempotents. -/
public theorem projection_independent {A Q R : Matrix V V ℝ} {d e : V → ℝ} (h : Resolves A Q d)
    (g : Resolves A R e) (θ : ℝ) (a : V) : projection Q d θ a = projection R e θ a := by
  let p := projection Q d θ a; let r := projection R e θ a
  have ep := projected_eigen h θ a
  have er := projected_eigen g θ a
  have p1 := proj_dot h a ep
  have r1 := proj_dot g a ep; have p2 := proj_dot h a er; have r2 := proj_dot g a er
  have zero : (p - r) ⬝ᵥ (p - r) = 0 := by
    rw [dotProduct_sub, sub_dotProduct, sub_dotProduct]
    change p ⬝ᵥ p = p a at p1
    change r ⬝ᵥ p = p a at r1; change p ⬝ᵥ r = r a at p2; change r ⬝ᵥ r = r a at r2; linarith
  exact sub_eq_zero.mp ((dotProduct_self_eq_zero.mp zero))

end SimpleGraph.StateTransfer
