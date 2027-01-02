/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EigenformWith
public import MathlibExt.NumberTheory.ModularForms.OldForms
public import MathlibExt.NumberTheory.ModularForms.TypeKEpsilon
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
public import Mathlib.NumberTheory.ModularForms.Petersson
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import MathlibExt.NumberTheory.ModularForms.AtkinLehnerSlash
import MathlibExt.NumberTheory.ModularForms.FrickeGamma0

/-!
# Primitive forms of type `(k, ε)` on `Γ₀(N)`

Let `N ≥ 1`, `k` an integer and `ε` a Dirichlet character mod `N`. This file defines, for cusp forms
of weight `k` on `Γ₁(N)`:

* `CuspForm.typeSubmodule N k ε`: the space `S_k(N, ε)` of cusp forms of type `(k, ε)` on `Γ₀(N)`,
  the preimage of `ModularForm.typeSubmodule N k ε`;
* `CuspForm.levelRaise`: the cusp form `z ↦ d^(k-1) g(dz)` on `Γ₁(N)` of a cusp form `g` on `Γ₁(M)`,
  for `M d ∣ N`, the slash by `ModularForm.heckeDiagMatrix d`;
* `CuspForm.oldSubmodule N k ε`: the old forms of `S_k(N, ε)`, spanned by the `g(dz)` for the proper
  divisors `M` of `N` mod which `ε` is defined, `g ∈ S_k(M, ε_M)` and `d ∣ N / M`;
* `CuspForm.peterssonGamma1`: the Petersson inner product on `Γ₁(N)`, `N ≥ 1`, through Mathlib's
  `UpperHalfPlane.petersson`, the standard fundamental domain `ModularGroup.fd` and the right
  cosets of `Γ₁(N)` in `SL₂(ℤ)`;
* `CuspForm.MemNewSubspace ε f`: `f ∈ S_k(N, ε)` is orthogonal to the old forms;
* `CuspForm.IsNormalizedNewform ε f`: `f` is a primitive form (normalized newform) of type `(k, ε)`,
  a nonzero form of the new subspace that is an eigenvector of the Hecke operators `T_p` for each
  prime `p ∤ N`, with `a₁ = 1`.

It also proves that, for a prime `p` dividing the level `N = p M` once, a weight `k ≥ 1` and a
Dirichlet character `ε_M` modulo `M` with `ε_M(-1) = (-1)^k`, Li's normalization of the
Atkin–Lehner operator at `p` squares to multiplication by `ε_M(p)` on `S_k(N, ε)`, where `ε` is the
character modulo `N` induced from `ε_M` (`CuspForm.liAtkinLehner_sq`). The weight and parity
premises are retained but unused by the proof.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530: §1.5 (forms of type `(k, ε)`), formula (1.6.1) (`T_p`), §1.7 (primitive forms).
* For `CuspForm.liAtkinLehner_sq`, as credited on the repository page
  `graph/roadmap/NumberTheory/algebraic-number-theory/galois-representations/`
  `deligne-serre-theorem-on-weight-one-forms/analytic-input-steps/proof-of-rankin-bound/`
  `square-of-li-s-atkin-lehner-operator.md`, which gives no full reference for it: W. Stein,
  *Newforms and Euler Products*, Math 252 lecture notes, 10 November 2003, §11.1, p. 94 (slash
  normalization) and p. 96, paragraph after Definition 11.1.8 (operator $W_q^M$ and its square),
  with exponent $1$, lower-left entry equal to the level and character induced from the level
  divided by the prime (not read; unverified).
-/

@[expose] public section

set_option autoImplicit false

open CongruenceSubgroup ModularFormClass UpperHalfPlane Matrix.SpecialLinearGroup
open scoped MatrixGroups Pointwise

namespace CuspForm

variable {N : ℕ} {k : ℤ}

/-- **The cusp forms of type $(k, \varepsilon)$ on $\Gamma_0(N)$**, $S_k(N, \varepsilon)$, as a
$\mathbb{C}$-subspace of the cusp forms of weight $k$ on $\Gamma_1(N)$: the preimage of
`ModularForm.typeSubmodule N k ε` under `CuspForm.toModularFormₗ`, that is, the $f$ with
$f((az + b)/(cz + d)) = \varepsilon(d) (cz + d)^k f(z)$ for
$\begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \Gamma_0(N)$ (`CuspForm.mem_typeSubmodule`).

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
(1974), 507–530, §1.5. -/
def typeSubmodule (N : ℕ) (k : ℤ) (ε : DirichletCharacter ℂ N) :
    Submodule ℂ (CuspForm (Gamma1 N) k) :=
  (ModularForm.typeSubmodule N k ε).comap CuspForm.toModularFormₗ

/-- Membership in $S_k(N, \varepsilon)$ is `CuspForm.HasNebentypus ε f`. -/
theorem mem_typeSubmodule {ε : DirichletCharacter ℂ N} {f : CuspForm (Gamma1 N) k} :
    f ∈ typeSubmodule N k ε ↔ HasNebentypus ε f :=
  Iff.rfl

/-- For $d \neq 0$ and $Md \mid N$, $\Gamma_1(N) \subseteq \delta^{-1} \Gamma_1(M) \delta$ with
$\delta = \begin{pmatrix} d & 0 \\ 0 & 1 \end{pmatrix}$ (`ModularForm.heckeDiagMatrix d`):
conjugating $\begin{pmatrix} a & b \\ c & e \end{pmatrix} \in \Gamma_1(N)$ by $\delta$ gives
$\begin{pmatrix} a & db \\ c/d & e \end{pmatrix} \in \Gamma_1(M)$. -/
theorem gamma1_le_conj {M d : ℕ} (hd : d ≠ 0) (hMd : M * d ∣ N) :
    (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (ModularForm.heckeDiagMatrix d)⁻¹ •
        (Gamma1 M : Subgroup (GL (Fin 2) ℝ)) := by
  intro x hx
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.1 hx
  rw [Gamma1_mem] at hγ
  obtain ⟨h00, h11, h10⟩ := hγ
  have hdN : (d : ℤ) ∣ (γ 1 0 : ℤ) := by
    have : ((N : ℕ) : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h10
    exact (Int.natCast_dvd_natCast.2 (Dvd.dvd.trans (Dvd.intro_left M rfl) hMd)).trans this
  obtain ⟨c', hc'⟩ := hdN
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd
  let γ' : SL(2, ℤ) := ⟨!![γ 0 0, d * γ 0 1; c', γ 1 1], by
    have hdet := γ.2
    rw [Matrix.det_fin_two] at hdet
    rw [Matrix.det_fin_two_of]
    rw [hc'] at hdet
    linear_combination hdet⟩
  have hNM : (M : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.2 ((Dvd.intro d rfl).trans hMd)
  have key : ∀ a : ℤ, (a : ZMod N) = 1 → (a : ZMod M) = 1 := fun a ha => by
    have h1 : ((a : ℤ) : ZMod N) = ((1 : ℤ) : ZMod N) := by simpa using ha
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
    have h2 : ((a : ℤ) : ZMod M) = ((1 : ℤ) : ZMod M) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]; exact hNM.trans h1
    simpa using h2
  refine Subgroup.mem_map.2 ⟨γ', ?_, ?_⟩
  · rw [Gamma1_mem]
    refine ⟨key _ h00, key _ h11, ?_⟩
    change ((c' : ℤ) : ZMod M) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 : ((N : ℕ) : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h10
    rw [hc'] at h1
    have h2 : (M : ℤ) * d ∣ d * c' :=
      (Int.natCast_dvd_natCast.2 hMd |>.trans (by exact_mod_cast h1))
    rw [mul_comm (M : ℤ)] at h2
    exact (Int.dvd_of_mul_dvd_mul_left hd' h2)
  · rw [← ConjAct.toConjAct_inv, inv_inv, ConjAct.toConjAct_smul, eq_mul_inv_iff_mul_eq]
    ext i j
    simp only [Units.val_mul, ModularForm.val_heckeDiagMatrix hd,
      Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe]
    have e00 : (γ' : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = γ 0 0 := rfl
    have e01 : (γ' : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = d * γ 0 1 := rfl
    have e10 : (γ' : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = c' := rfl
    have e11 : (γ' : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = γ 1 1 := rfl
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, e00, e01, e10, e11, hc'] <;> ring

/-- **Raising the level by $z \mapsto dz$.** For $d \neq 0$ and $Md \mid N$, a cusp form $g$ of
weight $k$ on $\Gamma_1(M)$ gives the cusp form
$g \mid_k \begin{pmatrix} d & 0 \\ 0 & 1 \end{pmatrix}$ of weight $k$ on $\Gamma_1(N)$, which is
$z \mapsto d^{k-1} g(dz)$ (`CuspForm.levelRaise_apply`):
Mathlib's `CuspForm.translate` by `ModularForm.heckeDiagMatrix d`, restricted to $\Gamma_1(N)$ by
`CuspForm.gamma1_le_conj`. -/
noncomputable def levelRaise {M d : ℕ} (hd : d ≠ 0) (hMd : M * d ∣ N)
    (g : CuspForm (Gamma1 M) k) : CuspForm (Gamma1 N) k :=
  (CuspForm.translate g (ModularForm.heckeDiagMatrix d)).restrict (gamma1_le_conj hd hMd)

/-- `levelRaise hd hMd g` is $z \mapsto d^{k-1} g(dz)$, by
`ModularForm.slash_heckeDiagMatrix_apply`; `ModularForm.coe_heckeDiagMatrix_smul` gives the action
$z \mapsto dz$. -/
theorem levelRaise_apply {M d : ℕ} (hd : d ≠ 0) (hMd : M * d ∣ N)
    (g : CuspForm (Gamma1 M) k) (τ : ℍ) :
    levelRaise hd hMd g τ = (d : ℂ) ^ (k - 1) * g (ModularForm.heckeDiagMatrix d • τ) := by
  rw [levelRaise, CuspForm.coe_restrict, CuspForm.coe_translate]
  exact ModularForm.slash_heckeDiagMatrix_apply k hd _ τ

/-- **The old forms of $S_k(N, \varepsilon)$.** The subspace spanned by the forms $z \mapsto g(dz)$,
up to the factor $d^{k-1}$ (`CuspForm.levelRaise`), for every $M \neq N$ dividing $N$ such that
$\varepsilon$ is defined mod $M$, that is, `ε = DirichletCharacter.changeLevel hM εM` for a
Dirichlet character $\varepsilon_M$ mod $M$, every $g \in S_k(M, \varepsilon_M)$, and every
$d \neq 0$ with $Md \mid N$. -/
def oldSubmodule (N : ℕ) (k : ℤ) (ε : DirichletCharacter ℂ N) :
    Submodule ℂ (CuspForm (Gamma1 N) k) :=
  Submodule.span ℂ {h | ∃ (M d : ℕ) (hd : d ≠ 0) (hMd : M * d ∣ N), M ≠ N ∧
    ∃ (hM : M ∣ N) (εM : DirichletCharacter ℂ M), ε = DirichletCharacter.changeLevel hM εM ∧
      ∃ g ∈ typeSubmodule M k εM, h = levelRaise hd hMd g}

/-- **The Petersson inner product on cusp forms on $\Gamma_1(N)$**, for $N \ge 1$. For cusp forms
$f$, $g$ of weight $k$ on $\Gamma_1(N)$,

$$\langle f, g \rangle = \sum_{r \in \Gamma_1(N) \backslash \mathrm{SL}_2(\mathbb{Z})}
\int_{\mathcal{D}} (f \mid_k r)(z)\, \overline{(g \mid_k r)(z)}\, y^k \, \frac{dx\, dy}{y^2},$$

with $\mathcal{D}$ the standard fundamental domain `ModularGroup.fd` of $\mathrm{SL}_2(\mathbb{Z})$,
$z = x + iy$, the hyperbolic measure of Mathlib's `MeasureSpace ℍ`, and a representative $r$ of
each right coset. The integrand is `UpperHalfPlane.petersson k (g ∣[k] r) (f ∣[k] r)`, equal to
$f(rz) \overline{g(rz)} \operatorname{Im}(rz)^k$. The sum is the integral of $f \bar g y^k\, d\mu$
over a fundamental domain for $\Gamma_1(N)$ when $-I \in \Gamma_1(N)$, that is, for $N \le 2$; for
$N > 2$ the cosets of $r$ and $-r$ are distinct and give equal summands, so the sum is twice that
integral. The factor does not affect orthogonality.

The pairing on $\Gamma_0(N)$ is `CuspForm.petersson`; this one is for forms on $\Gamma_1(N)$. -/
noncomputable def peterssonGamma1 [NeZero N] (f g : CuspForm (Gamma1 N) k) : ℂ :=
  ∑ᶠ r : Quotient (QuotientGroup.rightRel (Gamma1 N)),
    ∫ τ in ModularGroup.fd, UpperHalfPlane.petersson k (SlashAction.map k (mapGL ℝ r.out) ⇑g)
      (SlashAction.map k (mapGL ℝ r.out) ⇑f) τ

/-- **The new subspace of type $(k, \varepsilon)$.** For $N \ge 1$, $f$ lies in
$S_k(N, \varepsilon)^{\mathrm{new}}$: it lies in $S_k(N, \varepsilon)$ and is orthogonal,
$\langle f, h \rangle = 0$, to every old form $h$ (`CuspForm.oldSubmodule`) for the Petersson inner
product `CuspForm.peterssonGamma1`. The zero form lies in it. -/
def MemNewSubspace [NeZero N] (ε : DirichletCharacter ℂ N) (f : CuspForm (Gamma1 N) k) : Prop :=
  f ∈ typeSubmodule N k ε ∧ ∀ h ∈ oldSubmodule N k ε, peterssonGamma1 f h = 0

/-- **Primitive forms of type $(k, \varepsilon)$ on $\Gamma_0(N)$.** For $N \ge 1$, a primitive form
(normalized newform) is a nonzero $f = \sum_{n \ge 1} a_n q^n$ of the new subspace of type
$(k, \varepsilon)$ (`CuspForm.MemNewSubspace`) that is an eigenvector of the Hecke operator $T_p$
for each prime $p \nmid N$, given on $q$-expansions by Deligne and Serre's formula (1.6.1): for each
prime $p \nmid N$,

$$a_{pn} + \varepsilon(p)\, p^{k-1} a_{n/p} = \lambda_p\, a_n \qquad (n \ge 0,\ a_{n/p} = 0
\text{ if } p \nmid n),$$

which is `ModularForm.SatisfiesHeckeRecurrence ε f λ`; and $f$ is normalized by $a_1 = 1$. Here
$a_n$ is `ModularFormClass.qCoeff f n`.

`CuspForm.IsPrimitiveForm` states a different condition: a normalized eigenform for all the $T_p$
and $U_\ell$ whose system of eigenvalues does not occur at a proper divisor of the level. This
predicate states the definition by new forms and the Petersson inner product instead. The two
notions agree by Atkin–Lehner–Li theory; that equivalence is not proved here.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
(1974), 507–530, §1.7 ("On renvoie à [2] (dans le cas ε = 1) et à [6], [12], [13] (dans le
cas général) pour la définition des formes paraboliques primitives (« newforms ») de type (k, ε)
sur Γ₀(N). Si f = Σ aₙ qⁿ est une telle forme, on a a₁ = 1"); formula (1.6.1) for $T_p$. -/
def IsNormalizedNewform [NeZero N] (ε : DirichletCharacter ℂ N) (f : CuspForm (Gamma1 N) k) :
    Prop :=
  MemNewSubspace ε f ∧ f ≠ 0 ∧
    (∃ a : ℕ → ℂ, ModularForm.SatisfiesHeckeRecurrence ε (CuspForm.toModularFormₗ f) a) ∧
    qCoeff f 1 = 1

/-- For a primitive form and each prime $p \nmid N$, the eigenvalue of $T_p$ is $a_p$:
$a_{pn} + \varepsilon(p) p^{k-1} a_{n/p} = a_p a_n$ for $n \ge 0$, the case $n = 1$ of the
eigenvector condition giving $\lambda_p = a_p$. -/
theorem IsNormalizedNewform.hecke_recurrence [NeZero N] {ε : DirichletCharacter ℂ N}
    {f : CuspForm (Gamma1 N) k} (hf : IsNormalizedNewform ε f) {p : ℕ} (hp : p.Prime)
    (hpN : ¬ p ∣ N) (n : ℕ) :
    qCoeff f (p * n) + ε (p : ZMod N) * (p : ℂ) ^ (k - 1) *
        (if p ∣ n then qCoeff f (n / p) else 0) =
      qCoeff f p * qCoeff f n := by
  obtain ⟨-, -, ⟨a, ha⟩, h1⟩ := hf
  have ha' : ∀ n : ℕ, qCoeff f (p * n) + ε (p : ZMod N) * (p : ℂ) ^ (k - 1) *
      (if p ∣ n then qCoeff f (n / p) else 0) = a p * qCoeff f n := ha p hp hpN
  have hap : a p = qCoeff f p := by
    have := ha' 1
    simp only [mul_one, h1, Nat.Prime.not_dvd_one hp, ↓reduceIte, mul_zero, add_zero] at this
    exact this.symm
  rw [ha' n, hap]


/-! ### Li's Atkin–Lehner operator at a prime dividing the level once -/

section LiAtkinLehner

open ModularForm Matrix

variable {p M : ℕ}

-- The matrix `γ` with `W · W = p γ`, for an Atkin–Lehner datum `W` at `p` for the level `p M`.
private def liGammaMat (W : AtkinLehnerDatum (p * M) p) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(p : ℤ) * W.a ^ 2 + W.b * W.R, W.b * (W.a + 1); (p : ℤ) * W.R * (W.a + 1), W.R * W.b + p]

private lemma mat_mul_mat (W : AtkinLehnerDatum (p * M) p) :
    W.mat * W.mat = (p : ℤ) • liGammaMat W := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [AtkinLehnerDatum.mat, liGammaMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma det_liGammaMat (W : AtkinLehnerDatum (p * M) p) : (liGammaMat W).det = 1 := by
  rw [liGammaMat, Matrix.det_fin_two_of]
  linear_combination ((p : ℤ) * W.a - W.R * W.b + 1) * W.bezout

private def liGamma (W : AtkinLehnerDatum (p * M) p) : SL(2, ℤ) :=
  ⟨liGammaMat W, det_liGammaMat W⟩

private lemma liGamma_mem (W : AtkinLehnerDatum (p * M) p) : liGamma W ∈ Gamma0 (p * M) := by
  rw [Gamma0_mem]
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨W.a + 1, ?_⟩
  change (p : ℤ) * W.R * (W.a + 1) = ((p * M : ℕ) : ℤ) * (W.a + 1)
  rw [W.hM_int]

variable [Fact p.Prime] [NeZero M]

private lemma alGL_mul_alGL (W : AtkinLehnerDatum (p * M) p) :
    W.alGL * W.alGL = GeneralLinearGroup.scalar (Fin 2)
      (Units.mk0 (p : ℝ) (Nat.cast_ne_zero.2 (NeZero.ne p))) *
      SpecialLinearGroup.mapGL ℝ (liGamma W) := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, AtkinLehnerDatum.alGL_coe, ← Matrix.map_mul, mat_mul_mat,
    GeneralLinearGroup.coe_scalar, SpecialLinearGroup.mapGL_coe_matrix, Matrix.scalar_apply,
    ← Matrix.smul_eq_diagonal_mul]
  ext i j
  change algebraMap ℤ ℝ (((p : ℤ) • liGammaMat W) i j) = (p : ℝ) * algebraMap ℤ ℝ (liGammaMat W i j)
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast]

-- The lower-right entry of `γ` is a unit mod `p M`, and the induced character takes the value
-- `ε_M(p)` there.
private lemma changeLevel_liGamma (W : AtkinLehnerDatum (p * M) p) (εM : DirichletCharacter ℂ M) :
    εM.changeLevel (Dvd.intro_left p rfl) (((liGamma W) 1 1 : ℤ) : ZMod (p * M)) =
      εM (p : ZMod M) := by
  have hR : W.R = M := (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne p)) W.hM).symm
  set d : ℤ := W.R * W.b + p with hd
  have hγ : ((liGamma W) 1 1 : ℤ) = d := rfl
  set u : ℤ := -W.a * d + W.R * W.b * (W.a + 1) + p * W.a * (W.a + 1) with hu
  have hdu : d * u = 1 + ((p * M : ℕ) : ℤ) * (W.b * (W.a + 1) ^ 2) := by
    rw [W.hM_int, hu, hd]
    linear_combination ((p : ℤ) * W.a - W.R * W.b + 1) * W.bezout
  have hunit : IsUnit ((d : ℤ) : ZMod (p * M)) := by
    refine isUnit_iff_exists_inv.2 ⟨((u : ℤ) : ZMod (p * M)), ?_⟩
    rw [← Int.cast_mul, hdu, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨v, hv⟩ := hunit
  rw [hγ, ← hv, DirichletCharacter.changeLevel_eq_cast_of_dvd, hv,
    ZMod.cast_intCast (Dvd.intro_left p rfl), hd, hR]
  push_cast
  simp

/-- **Square of Li's Atkin–Lehner operator at a prime dividing the level once.** Let $N=pM$ with
$p$ prime, $M\ge 1$ and $p\nmid M$. Let $k\ge 1$ be an integer and let $\varepsilon_M$ be a
Dirichlet character modulo $M$ with $\varepsilon_M(-1)=(-1)^k$. Write $\varepsilon$ for the
character modulo $N$ induced by $\varepsilon_M$.

Choose integers $a,b$ with $pa-Mb=1$ and put
$W=\left(\begin{smallmatrix}pa&b\\ N&p\end{smallmatrix}\right)$. For a complex-valued function
$g$ on the upper half-plane, use the normalization

$$
(g\mid V_p^N)(z)=p^{k/2}(Nz+p)^{-k}g\left(\frac{paz+b}{Nz+p}\right).
$$

Here the determinant factor is $p^{k/2}$ rather than the $p^{k-1}$ of the weight-$k$
Atkin–Lehner slash by $W$. For every cusp form $f\in S_k(N,\varepsilon)$, with the same $W$ in
both applications,

$$
(f\mid V_p^N)\mid V_p^N=\varepsilon_M(p)f.
$$

The character value is taken modulo $M$, not modulo $N$.

Here the integers $a, b$ are those of an Atkin–Lehner datum for $N$ at $p$, whose complementary
factor is $M$, and $V_p^N$ is $p^{1-k/2}$ times the weight-$k$ Atkin–Lehner slash by $W$, whose
determinant factor is $p^{k-1}$. The hypotheses $p\nmid M$, $k\ge 1$ and
$\varepsilon_M(-1)=(-1)^k$ are the page's; they are retained but unused by the proof, the integers
$a, b$ already forcing $p\nmid M$.

Source: as stated on the repository page
`graph/roadmap/NumberTheory/algebraic-number-theory/galois-representations/`
`deligne-serre-theorem-on-weight-one-forms/analytic-input-steps/proof-of-rankin-bound/`
`square-of-li-s-atkin-lehner-operator.md`, which gives no full reference for it and credits
W. Stein, *Newforms and Euler Products*, Math 252 lecture notes, 10 November 2003, §11.1, p. 94
(slash normalization) and p. 96, paragraph after Definition 11.1.8 (operator $W_q^M$ and its
square), with exponent $1$, lower-left entry equal to the level and character induced from the
level divided by the prime (not read; unverified). -/
theorem liAtkinLehner_sq (_hpM : ¬ p ∣ M) (_hk : 1 ≤ k) (εM : DirichletCharacter ℂ M)
    (_hε : εM (-1) = (-1) ^ k) (W : AtkinLehnerDatum (p * M) p)
    (f : CuspForm (Gamma1 (p * M)) k)
    (hf : f ∈ typeSubmodule (p * M) k (εM.changeLevel (Dvd.intro_left p rfl))) :
    let V : (ℍ → ℂ) → ℍ → ℂ := fun g => (((p : ℝ) ^ (1 - (k : ℝ) / 2) : ℝ) : ℂ) • alSlash W k g
    V (V ⇑f) = εM (p : ZMod M) • ⇑f := by
  intro V
  set c : ℂ := (((p : ℝ) ^ (1 - (k : ℝ) / 2) : ℝ) : ℂ) with hc
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  -- `alSlash W k` is `ℂ`-linear, the determinant `p` being positive.
  have hlin : ∀ (e : ℂ) (g : ℍ → ℂ), alSlash W k (e • g) = e • alSlash W k g := by
    intro e g
    have hdet : 0 < ((W.alGL).det : ℝ) := by rw [W.val_det_alGL]; exact hp0
    rw [alSlash_def, alSlash_def, smul_slash]
    simp only [σ, hdet, ↓reduceIte, ContinuousAlgEquiv.refl_apply]
  -- The slash by `γ ∈ Γ₀(p M)` is multiplication by the character value.
  have hneb : ⇑f ∣[k] SpecialLinearGroup.mapGL ℝ (liGamma W) =
      εM.changeLevel (Dvd.intro_left p rfl) (((liGamma W) 1 1 : ℤ) : ZMod (p * M)) • ⇑f := by
    ext τ
    have h := (mem_typeSubmodule.1 hf) (liGamma W) (liGamma_mem W) τ
    have hden := denom_ne_zero (SpecialLinearGroup.mapGL ℝ (liGamma W)) τ
    have e : (⇑f ∣[k] SpecialLinearGroup.mapGL ℝ (liGamma W)) = ⇑f ∣[k] (liGamma W) :=
      (SL_slash _ _).symm
    have hd : denom (SpecialLinearGroup.mapGL ℝ (liGamma W)) τ =
        (((liGamma W) 1 0 : ℤ) : ℂ) * (τ : ℂ) + (((liGamma W) 1 1 : ℤ) : ℂ) := by
      simp [denom, SpecialLinearGroup.mapGL_coe_matrix]
    rw [e, SL_slash_apply, h, Pi.smul_apply, smul_eq_mul]
    change _ * (_ * _) * (denom (SpecialLinearGroup.mapGL ℝ (liGamma W)) τ) ^ (-k) = _
    rw [hd] at hden ⊢
    rw [_root_.zpow_neg]
    field_simp
  have hscal : c * c * (p : ℂ) ^ (k - 2) = 1 := by
    have h1 : ((p : ℝ) ^ (1 - (k : ℝ) / 2)) * ((p : ℝ) ^ (1 - (k : ℝ) / 2)) *
        ((p : ℝ) ^ ((k - 2 : ℤ) : ℝ)) = 1 := by
      rw [← Real.rpow_add hp0, ← Real.rpow_add hp0]
      norm_num
      ring_nf
      simp
    have h2 : (p : ℂ) ^ (k - 2) = (((p : ℝ) ^ ((k - 2 : ℤ) : ℝ) : ℝ) : ℂ) := by
      rw [Real.rpow_intCast]
      push_cast
      rfl
    rw [hc, h2, ← Complex.ofReal_mul, ← Complex.ofReal_mul, h1, Complex.ofReal_one]
  simp only [V]
  rw [hlin, smul_smul, alSlash_def, alSlash_def, ← SlashAction.slash_mul, alGL_mul_alGL,
    SlashAction.slash_mul, slash_scalar_natCast, smul_slash, hneb, changeLevel_liGamma, ← hc]
  have hdetγ : 0 < ((SpecialLinearGroup.mapGL ℝ (liGamma W)).det : ℝ) := by simp
  simp only [σ, hdetγ, ↓reduceIte, ContinuousAlgEquiv.refl_apply]
  rw [smul_smul, smul_smul, hscal, one_mul]

end LiAtkinLehner

end CuspForm

end
