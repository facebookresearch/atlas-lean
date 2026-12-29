/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Poincaré series of modular invariant rings (Kourovka Notebook Problem 12.36)

Kourovka Notebook, Archive of Solved Problems, Problem 12.36 (D. Carlisle, P. H. Kropholler): for `G
≤ GL(V)`, `V` an `n`-dimensional space over `𝔽ₚ`, the Poincaré series `∑ₘ bₘ tᵐ` of `T = S(V*)^G`
has a Laurent expansion `∑_{i ≥ -n} aᵢ (1 - t)ⁱ` about `t = 1` with `a_{-n} = 1/|G|`. Conjecture:
`a_{-n+1} = r/(2|G|)`, where `r = ∑_W ((p - 1) α_W + s_W - 1)` over the maximal subspaces `W` of
`V`, `|G_W| = p^{α_W} s_W` with `p ∤ s_W`, and `G_W` is the pointwise stabilizer of `W`.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Field.ZMod
public import MathlibExt.RingTheory.OrbitSeries.GradedFiniteness
import MathlibExt.Algebra.IsInvariant
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown

@[expose] public section

namespace MathlibExt.GroupTheory.InvariantRingPoincareSeriesKourovka12Problem36Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 12.36 (D.
Carlisle, P. H. Kropholler). UnsolvedMath record UM-00700855 (`KOU-12.36`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`V = 𝔽ₚⁿ` with `G` acting on column vectors, `S(V*) = 𝔽ₚ[x₀, …, x_{n-1}]` (coordinate functions),
and `T` consists of the polynomials `f` with `f(g x) = f(x)` (formal linear substitution) for all `g
∈ G`; `bₘ = dim Tₘ`. The Laurent expansion is encoded by polynomials `A, B ∈ ℚ[t]` with `B(1) ≠ 0`
and `B (1 - t)ⁿ P = A` in `ℚ⟦t⟧`. For every `G` such `A, B` exist: `P` is rational (Hilbert-Serre)
and, as the problem states, `(1 - t)ⁿ P` has no pole at `t = 1`. Any two such pairs `(A, B)`, `(A₂,
B₂)` satisfy `A B₂ = A₂ B` (multiply `B (1 - t)ⁿ P = A` by `B₂`), so the rational function `A/B = (1
- t)ⁿ P = ∑ᵢ aᵢ₋ₙ (1 - t)ⁱ` is determined by `G` and the stated value is `a_{-n+1} = -(A/B)'(1)` for
every choice. Maximal subspaces are the coatoms of the subspace lattice (for `n = 0` there are none,
`r = 0`, and both sides vanish). For `n = 1` and `|G| = d` the statement reads `(d - 1)/(2d) = (d -
1)/(2d)`.
-/

open MvPolynomial

/-- **Linear substitution by a matrix.** For natural numbers $p$ and $n$ and an $n \times n$ matrix
$g$ over $\mathbb{Z}/p\mathbb{Z}$, the linear substitution by $g$ is the
$\mathbb{Z}/p\mathbb{Z}$-algebra endomorphism of the polynomial ring
$(\mathbb{Z}/p\mathbb{Z})[x_0, \dots, x_{n-1}]$ that sends each variable $x_i$ to
$\sum_j g_{ij} x_j$. Viewing polynomials as functions on $V = (\mathbb{Z}/p\mathbb{Z})^n$, it sends
$f$ to the function $x \mapsto f(gx)$. -/
noncomputable def linSubst {p n : ℕ} (g : Matrix (Fin n) (Fin n) (ZMod p)) :
    MvPolynomial (Fin n) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin n) (ZMod p) :=
  aeval fun i => ∑ j, C (g i j) * X j

/-- **Homogeneous component of the invariant ring.** For natural numbers $p$ and $n$, a subgroup
$G$ of $\mathrm{GL}_n(\mathbb{Z}/p\mathbb{Z})$ and $m \in \mathbb{N}$, the degree-$m$ component
$T_m$ of the invariant ring $T$ of $G$ is the $\mathbb{Z}/p\mathbb{Z}$-submodule of the polynomial
ring $(\mathbb{Z}/p\mathbb{Z})[x_0, \dots, x_{n-1}]$ consisting of the homogeneous polynomials $f$
of degree $m$ that are fixed by the linear substitution $x_i \mapsto \sum_j g_{ij} x_j$ of every
$g \in G$, that is, with $f(gx) = f(x)$ as polynomials for all $g \in G$, where
$x = (x_0, \dots, x_{n-1})$ is the column vector of variables. -/
noncomputable def invariantComponent {p n : ℕ} (G : Subgroup (GL (Fin n) (ZMod p))) (m : ℕ) :
    Submodule (ZMod p) (MvPolynomial (Fin n) (ZMod p)) :=
  homogeneousSubmodule (Fin n) (ZMod p) m ⊓
    ⨅ g ∈ G, LinearMap.ker
      ((linSubst (g : Matrix (Fin n) (Fin n) (ZMod p))).toLinearMap - LinearMap.id)

/-- **Poincaré series of the invariant ring.** For natural numbers $p$ and $n$ and a subgroup $G$
of $\mathrm{GL}_n(\mathbb{Z}/p\mathbb{Z})$, the Poincaré series of the invariant ring $T$ of $G$
is the formal power series $P(t) = \sum_{m \ge 0} b_m t^m$ over $\mathbb{Q}$, where $b_m$ is the
rank over $\mathbb{Z}/p\mathbb{Z}$ (the dimension, when $p$ is prime) of the degree-$m$
homogeneous component $T_m$ of $T$. -/
noncomputable def poincareSeries {p n : ℕ} (G : Subgroup (GL (Fin n) (ZMod p))) :
    PowerSeries ℚ :=
  PowerSeries.mk fun m => (Module.finrank (ZMod p) (invariantComponent G m) : ℚ)

/-- **Pointwise stabilizer.** For natural numbers $p$ and $n$, a subgroup $G$ of
$\mathrm{GL}_n(\mathbb{Z}/p\mathbb{Z})$ and a submodule $W$ of $V = (\mathbb{Z}/p\mathbb{Z})^n$,
the pointwise stabilizer $G_W$ of $W$ in $G$ is the set of all $g \in G$ with $g w = w$ for every
$w \in W$, where $g$ acts on column vectors by matrix multiplication. -/
def pointwiseStabilizer {p n : ℕ} (G : Subgroup (GL (Fin n) (ZMod p)))
    (W : Submodule (ZMod p) (Fin n → ZMod p)) : Set (GL (Fin n) (ZMod p)) :=
  {g | g ∈ G ∧ ∀ w ∈ W, (g : Matrix (Fin n) (Fin n) (ZMod p)).mulVec w = w}

/-- **Hyperplane term.** For natural numbers $p$ and $n$, a subgroup $G$ of
$\mathrm{GL}_n(\mathbb{Z}/p\mathbb{Z})$ and a submodule $W$ of $V = (\mathbb{Z}/p\mathbb{Z})^n$, let
$N$ be the number of elements of the pointwise stabilizer $G_W$ of $W$ in $G$ (taken to be $0$
if $G_W$ is infinite), let $\alpha_W$ be the exponent of $p$ in the prime factorization of $N$
(which is $0$ unless $p$ is prime and $N \ne 0$), and let $s_W = N / p^{\alpha_W}$, so that
$N = p^{\alpha_W} s_W$ and $p \nmid s_W$ when $p$ is prime and $N \ne 0$. The hyperplane term of
$W$ is the rational number $(p - 1) \alpha_W + s_W - 1$. -/
noncomputable def hyperplaneTerm {p n : ℕ} (G : Subgroup (GL (Fin n) (ZMod p)))
    (W : Submodule (ZMod p) (Fin n → ZMod p)) : ℚ :=
  let N := Nat.card (pointwiseStabilizer G W)
  (((p - 1) * N.factorization p : ℕ) : ℚ) + ((N / p ^ N.factorization p : ℕ) : ℚ) - 1

/-- **Hyperplane sum.** For natural numbers $p$ and $n$ and a subgroup $G$ of
$\mathrm{GL}_n(\mathbb{Z}/p\mathbb{Z})$, the hyperplane sum of $G$ is the rational number
$r = \sum_W ((p - 1) \alpha_W + s_W - 1)$, where $W$ runs over the maximal proper submodules
of $V = (\mathbb{Z}/p\mathbb{Z})^n$ (the hyperplanes of $V$ when $p$ is prime) and
$(p - 1) \alpha_W + s_W - 1$ is the hyperplane term of $W$: here $N_W$ is the number of elements
of the pointwise stabilizer $G_W$ of $W$ in $G$ (taken to be $0$ if $G_W$ is infinite),
$\alpha_W$ is the exponent of $p$ in the prime factorization of $N_W$ (which is $0$ unless $p$
is prime and $N_W \ne 0$), and $s_W = N_W / p^{\alpha_W}$, so that $N_W = p^{\alpha_W} s_W$.
The sum is defined to be $0$ if infinitely many of its terms are nonzero, which can happen only
for $p = 0$. -/
noncomputable def hyperplaneSum {p n : ℕ} (G : Subgroup (GL (Fin n) (ZMod p))) : ℚ :=
  ∑ᶠ (W : Submodule (ZMod p) (Fin n → ZMod p)) (_ : IsCoatom W), hyperplaneTerm G W

/-- **Carlisle–Kropholler conjecture on the second Laurent coefficient (Kourovka 12.36).** The
statement that for every prime $p$, every $n \in \mathbb{N}$ and every subgroup $G$ of
$\mathrm{GL}_n(\mathbb{F}_p)$, with $P(t)$ the Poincaré series of the invariant ring of $G$ and
$r$ the hyperplane sum of $G$, there are polynomials $A, B \in \mathbb{Q}[t]$ with $B(1) \ne 0$
and $B(t) (1 - t)^n P(t) = A(t)$ in $\mathbb{Q}[[t]]$ such that
$$\frac{A(1) B'(1) - A'(1) B(1)}{B(1)^2} = \frac{r}{2 |G|}.$$

Here $(1 - t)^n P(t) = A(t) / B(t) = a_{-n} + a_{-n+1} (1 - t) + \cdots$, where
$P(t) = \sum_{i \ge -n} a_i (1 - t)^i$ is the Laurent expansion of $P$ at $t = 1$, so the left
side is $a_{-n+1} = -(A / B)'(1)$, and the conjecture says $a_{-n+1} = r / (2 |G|)$. -/
def poincareSeriesSecondCoefficient : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (n : ℕ) (G : Subgroup (GL (Fin n) (ZMod p))),
    ∃ A B : Polynomial ℚ, B.eval 1 ≠ 0 ∧
      ((B * (1 - Polynomial.X) ^ n : Polynomial ℚ) : PowerSeries ℚ) * poincareSeries G =
        (A : PowerSeries ℚ) ∧
      (A.eval 1 * (Polynomial.derivative B).eval 1 - (Polynomial.derivative A).eval 1 * B.eval 1) /
          B.eval 1 ^ 2 = hyperplaneSum G / (2 * Nat.card G)

end MathlibExt.GroupTheory.InvariantRingPoincareSeriesKourovka12Problem36Wanted

namespace MathlibExt.OrbitSeries

open MvPolynomial GroupTheory.InvariantRingPoincareSeriesKourovka12Problem36Wanted

noncomputable section

variable {p n : ℕ}

local notation "S" => MvPolynomial (Fin n) (ZMod p)
local notation "V" => GL (Fin n) (ZMod p)

variable {G : Subgroup (GL (Fin n) (ZMod p))}

/-- Substitution on formal polynomials by an element of the matrix subgroup `G`. -/
def substBy (g : G) : S →ₐ[ZMod p] S := linSubst g.val.val

/-- By `MvPolynomial.aeval_X`, the substituted coordinate is the linear form given by
the corresponding matrix row. -/
theorem substBy_X (g : G) (i : Fin n) :
    substBy g (X i) = ∑ j, C (g.val.val i j) * X j := by
  exact aeval_X _ _

/-- Substitution by the identity fixes every polynomial. -/
@[simp] theorem substBy_one (f : S) : substBy (1 : G) f = f := by
  have e : substBy (1 : G) = AlgHom.id (ZMod p) S := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [substBy_X, Matrix.one_apply, ite_mul]
  rw [e]; rfl

/-- Composing two substitutions reverses the order of the matrix factors. -/
theorem substBy_mul (g h : G) (f : S) : substBy (g * h) f = substBy h (substBy g f) := by
  have e : substBy (g * h) = (substBy h).comp (substBy g) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, substBy_X, map_sum, map_mul]
    change ∑ j, C ((g.val.val * h.val.val) i j) * X j = _
    simp only [substBy, linSubst, aeval_C, algebraMap_eq, Matrix.mul_apply, map_sum,
      Finset.sum_mul, map_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [e]; rfl

/-- Linear substitution preserves a specified homogeneous degree, by
`MvPolynomial.IsHomogeneous.aeval` with linear inputs. -/
theorem substBy_homogeneous (g : G) {f : S} {m : ℕ} (hf : f.IsHomogeneous m) :
    (substBy g f).IsHomogeneous m := by
  simpa only [substBy, linSubst, one_mul] using hf.aeval (n := 1)
    (fun i => ∑ j, C (g.val.val i j) * X j : Fin n → S)
    (fun i => IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _)

/-- Linear substitution commutes with taking a homogeneous component of any degree. -/
theorem substBy_component (g : G) (f : S) (m : ℕ) :
    substBy g (homogeneousComponent m f) = homogeneousComponent m (substBy g f) := by
  rw [← sum_homogeneousComponent f]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [homogeneousComponent_of_mem (homogeneousComponent_mem i f),
    homogeneousComponent_of_mem (mem_homogeneousSubmodule i _ |>.mpr
      (substBy_homogeneous g (homogeneousComponent_isHomogeneous i f)))]
  split <;> simp

/-- The opposite of a matrix subgroup over `ZMod p` acts on polynomials by substitution,
since `substBy_mul` reverses the order of the factors. -/
scoped instance substAction (G : Subgroup V) : MulSemiringAction Gᵐᵒᵖ S where
  smul g f := substBy g.unop f
  one_smul := substBy_one (G := G)
  mul_smul g h := substBy_mul h.unop g.unop
  smul_zero g := map_zero (substBy g.unop)
  smul_one g := map_one (substBy g.unop)
  smul_add g := map_add (substBy g.unop)
  smul_mul g := map_mul (substBy g.unop)

/-- The substitution action commutes with multiplication by scalars from `ZMod p`. -/
scoped instance substComm (G : Subgroup V) : SMulCommClass Gᵐᵒᵖ (ZMod p) S where
  smul_comm g c f := map_smul (substBy g.unop) c f

/-- The `FixedPoints.subalgebra` for the substitution action of the opposite of `G`. -/
def fixedRing (G : Subgroup V) : Subalgebra (ZMod p) S :=
  FixedPoints.subalgebra (ZMod p) S Gᵐᵒᵖ

/-- By `FixedPoints.mem_subalgebra`, a polynomial lies in `fixedRing G` exactly when
every matrix in `G` fixes it under substitution. -/
theorem mem_fixedRing {f : S} : f ∈ fixedRing G ↔ ∀ g : G, substBy g f = f := by
  rw [fixedRing, FixedPoints.mem_subalgebra, MulOpposite.forall]
  rfl

/-- A polynomial belongs to the specified invariant component exactly when it is homogeneous
of that degree and lies in the fixed subalgebra. -/
theorem mem_invariantComponent {f : S} {m : ℕ} :
    f ∈ invariantComponent G m ↔ f.IsHomogeneous m ∧ f ∈ fixedRing G := by
  simp only [invariantComponent, Submodule.mem_inf, mem_homogeneousSubmodule, mem_fixedRing,
    Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, AlgHom.toLinearMap_apply,
    LinearMap.id_apply, sub_eq_zero]
  exact and_congr_right fun _ => ⟨fun h g => h g.val g.property, fun h g hg => h ⟨g, hg⟩⟩

variable [Fact p.Prime]

/-- For a matrix subgroup over the prime field the polynomial ring is finite over the fixed
subalgebra, which is of finite type over the field, by
`Algebra.IsInvariant.moduleFinite_and_finiteType_of_finiteType`. -/
theorem finite_fixedRing (G : Subgroup V) :
    Module.Finite (fixedRing G) S ∧ Algebra.FiniteType (ZMod p) (fixedRing G) := by
  have : Finite Gᵐᵒᵖ := Finite.of_injective MulOpposite.unop MulOpposite.unop_injective
  exact Algebra.IsInvariant.moduleFinite_and_finiteType_of_finiteType
    (ZMod p) (FixedPoints.subalgebra (ZMod p) S Gᵐᵒᵖ) S Gᵐᵒᵖ

/-- The fixed subalgebra of a matrix subgroup over the prime field has a finite family of
homogeneous algebra generators of positive degrees. The family may be empty. -/
theorem homogeneous_generators (G : Subgroup V) :
    ∃ (ι : Type) (_ : Finite ι) (x : ι → fixedRing G) (w : ι → ℕ),
      Algebra.adjoin (ZMod p) (Set.range x) = ⊤ ∧
      (∀ i, 0 < w i) ∧ ∀ i, (x i : S).IsHomogeneous (w i) := by
  classical
  have := (finite_fixedRing G).2
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ZMod p) (A := fixedRing G)
  let piece (a : fixedRing G) (j : ℕ) : fixedRing G :=
    ⟨homogeneousComponent j a.val, mem_fixedRing.mpr fun g => by
      rw [substBy_component, mem_fixedRing.mp a.property g]⟩
  let ι := Σ a : s, Fin a.val.val.totalDegree
  let w (i : ι) := i.2.val + 1
  let x (i : ι) := piece i.1.val (w i)
  refine ⟨ι, inferInstance, x, w, ?_, fun _ => Nat.succ_pos _,
    fun _ => homogeneousComponent_isHomogeneous _ _⟩
  apply top_unique
  rw [← hs]
  apply Algebra.adjoin_le
  intro a ha
  have eq : a = ∑ j ∈ Finset.range (a.val.totalDegree + 1), piece a j := by
    apply Subtype.ext
    change a.val = (fixedRing G).val (∑ j ∈ Finset.range (a.val.totalDegree + 1), piece a j)
    rw [map_sum]
    exact (sum_homogeneousComponent a.val).symm
  rw [eq]
  refine Subalgebra.sum_mem _ fun j hj => ?_
  cases j with
  | zero =>
    have h : piece a 0 = algebraMap (ZMod p) (fixedRing G) (a.val.coeff 0) :=
      Subtype.ext (homogeneousComponent_zero a.val)
    rw [h]
    exact Subalgebra.algebraMap_mem _ _
  | succ j =>
    have hj' := Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hj)
    exact Algebra.subset_adjoin ⟨⟨⟨a, ha⟩, ⟨j, hj'⟩⟩, rfl⟩

/-- For the polynomial ring in `n + 1` variables over the prime field, multiplying its
Hilbert series by `(1 - X)^(n + 1)` gives constant term one and linear term zero at one. -/
theorem polynomial_jet (p n : ℕ) [Fact p.Prime] :
    PoleJet (hilbert (k := ZMod p) (M := MvPolynomial (Fin (n + 1)) (ZMod p))
      (homogeneousSubmodule (Fin (n + 1)) (ZMod p))) (n + 1) 1 0 := by
  let H := homogeneousSubmodule (Fin (n + 1)) (ZMod p)
  have eq : hilbert H = PowerSeries.mk (fun m => ((n + m).choose n : ℚ)) := by
    ext m
    rw [hilbert, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    congr 1
    unfold H
    rw [homogeneousSubmodule_eq_finsupp_supported]
    refine (Module.finrank_eq_nat_card_basis
      (basisRestrictSupport (ZMod p) {d : Fin (n + 1) →₀ ℕ | d.degree = m})).trans ?_
    refine (Nat.card_congr (Sym.equivNatSum (Fin (n + 1)) m).symm).trans ?_
    rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin,
      show n + 1 + m - 1 = n + m by omega, Nat.choose_symm_add]
  refine ⟨1, 1, fun i => ?_, by simp, ?_, by simp, by simp⟩
  · rw [Polynomial.coeff_one]; split <;> simp
  · rw [one_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_X, mul_comm, eq]
    exact PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one ℚ n

/-- In `n + 1` variables over the prime field, the series of invariants for any matrix subgroup
is rational with pole order at most `n + 1` at one. -/
theorem invariant_poleBound (G : Subgroup (GL (Fin (n + 1)) (ZMod p))) :
    PoleBound (poincareSeries G) (n + 1) := by
  let H := homogeneousSubmodule (Fin (n + 1)) (ZMod p)
  have hH (m : ℕ) : FiniteDimensional (ZMod p) (H m) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ m)
  have le : invariantComponent G ≤ H := fun _ => inf_le_left
  let _ := (finite_fixedRing G).1
  let _ := (finite_fixedRing G).2
  let _ := Algebra.FiniteType.isNoetherianRing (ZMod p) (fixedRing G)
  obtain ⟨ι, hι, x, w, gen, pos, hom⟩ := homogeneous_generators G
  let _ := Fintype.ofFinite ι
  have stable : Stable x w (invariantComponent G) := by
    intro i m v hv
    obtain ⟨hm, he⟩ := mem_invariantComponent.mp hv
    apply mem_invariantComponent.mpr
    change ((x i).val * v).IsHomogeneous (m + w i) ∧ (x i).val * v ∈ fixedRing G
    rw [add_comm m (w i)]
    exact ⟨(hom i).mul hm, (fixedRing G).mul_mem (x i).property he⟩
  let _ : DirectSum.Decomposition H := MvPolynomial.decomposition
  have ind := (DirectSum.Decomposition.isInternal H).submodule_iSupIndep.mono le
  have fin (m : ℕ) := Submodule.finiteDimensional_of_le (le m)
  have hb : Stable x w (⊥ : ℕ → Submodule (ZMod p) (MvPolynomial (Fin (n + 1)) (ZMod p))) :=
    fun _ _ v hv => by
      rw [Pi.bot_apply, Submodule.mem_bot] at hv
      rw [hv, smul_zero]; exact Submodule.zero_mem _
  have hz : hilbert (⊥ : ℕ → Submodule (ZMod p) (MvPolynomial (Fin (n + 1)) (ZMod p))) = 0 := by
    ext; simp [hilbert]
  have h := poleBound_sub gen pos ind fin bot_le stable hb
  rw [hz, sub_zero] at h
  exact h.of_le ⟨_, _, polynomial_jet p n⟩ (by intro j; simp [hilbert]) (hilbert_mono le hH)

end

end MathlibExt.OrbitSeries
