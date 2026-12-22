/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ExpanderCodeDistance
public import Mathlib.Algebra.Field.ZMod

/-!
# Tanner dimension and dependencies between lifted local checks

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§11.4.1, Lemma 11.4.3, p. 216. GRS states a lower bound for a common binary local code on a
right-regular graph. The heterogeneous finite-dimensional field formulation and equality criterion
in terms of check dependencies are proved here; expansion and distance are not asserted.
-/

public section

namespace Cslib.CodingTheory.TannerChecks

open Cslib.CodingTheory LinearCode Finset Module LinearMap Matrix

variable {F V J : Type*} [Field F] {P : J → Type*}

/-- **Tanner code on ordered check ports.**
For a field $F$, let check $j$ read variable $p_j(i)$ at port $i$ and impose the linear code
$C_j$ on that port word. A global word belongs to this subspace exactly when every ordered
restriction belongs to its prescribed local code. The variables are not checks or edges unless
chosen to be so. A variable may be read by several checks or twice by the same check.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§11.4, Definition 11.4.1, p. 215, and Lemma 11.4.3, p. 216: the source uses one binary code on
equal-size views for its design bound; this ordered-port subspace with varying local codes over a
field is defined here. -/
@[expose] def code (p : (j : J) → P j → V) (C : (j : J) → LinearCode F (P j)) : LinearCode F V :=
  ⨅ j, (C j).comap (LinearMap.funLeft F F (p j))

variable [Fintype J] [∀ j, Fintype (P j)] [DecidableEq V]

/-- **Assembly of local dual words at the shared variables.**
For a finite check set, finite port sets and decidable variable equality, let $C_j$ be the
local linear code over a field $F$ at check $j$, and $p_j(i)$ the variable read at port $i$.
Given one dual word $a_j$ per check, add its $i$th coefficient to the global entry at $p_j(i)$.
Repeated occurrences add, including cancellation in the field. The kernel is the space of
dependencies among these lifted local dual words; no local basis choices are required.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§11.4, proof of Lemma 11.4.3, p. 216: the binary design bound counts local constraints and allows
dependence. This explicit linear assembly is defined here. -/
@[expose] noncomputable def assembly (p : (j : J) → P j → V) (C : (j : J) → LinearCode F (P j)) :
    ((j : J) → (C j).dual) →ₗ[F] (V → F) :=
  ∑ j, ∑ i : P j, (single F (fun _ : V ↦ F) (p j i)).comp
    ((proj i).comp ((C j).dual.subtype.comp (proj j)))

variable [Fintype V]

private lemma pairing (p : (j : J) → P j → V) (C : (j : J) → LinearCode F (P j))
    (a : (j : J) → (C j).dual) (x : V → F) :
    assembly p C a ⬝ᵥ x = ∑ j, (a j).val ⬝ᵥ (x ∘ p j) := by
  rw [assembly, LinearMap.sum_apply]
  simp_rw [LinearMap.sum_apply]
  change (∑ j, ∑ i : P j, Pi.single (p j i) ((a j).val i)) ⬝ᵥ x = _
  simp_rw [sum_dotProduct, single_dotProduct]; rfl

/-- **The global dual is exactly the image of the assembled local duals.**
For finitely many variables and checks and finite port sets, fix over a field $F$ a local code
$C_j$ and an ordered port map $p_j$ for every check. With decidable variable equality, the
global dual consists precisely of sums of lifted local dual words. In particular the dimension
of the global code plus the rank of the assembly equals the number of variables.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§11.4, proof of Lemma 11.4.3, p. 216: the book bounds binary codimension by the number of local
constraints. The dual image and exact rank are proved here for ordered heterogeneous constraints
over a field. -/
theorem dual_eq_range (p : (j : J) → P j → V) (C : (j : J) → LinearCode F (P j)) :
    (code p C).dual = (assembly p C).range ∧
      finrank F (code p C) + finrank F (assembly p C).range = Fintype.card V := by
  classical
  have h : code p C = dual (assembly p C).range := by
    ext x
    rw [code, Submodule.mem_iInf, mem_dual]
    constructor
    · rintro hx _ ⟨a, rfl⟩
      rw [dotProduct_comm, pairing]
      exact sum_eq_zero fun j _ ↦ mem_dual.mp (a j).property _ (hx j)
    · intro hx j
      change (x ∘ p j) ∈ C j
      rw [← dual_dual (C j), mem_dual]
      intro a ha
      let z : (l : J) → (C l).dual := Pi.single j ⟨a, ha⟩
      have hz := hx _ (mem_range_self (assembly p C) z)
      rw [dotProduct_comm, pairing, sum_eq_single j] at hz
      · simpa [z, dotProduct_comm] using hz
      · intro l _ hlj; simp [z, Pi.single_eq_of_ne hlj]
      · simp
  have he : (code p C).dual = (assembly p C).range := by rw [h, dual_dual]
  exact ⟨he, he ▸ finrank_add_finrank_dual (code p C)⟩

/-- **Exact Tanner dimension defect and the no-dependency criterion.**
Let a finite family of checks on finitely many variables with decidable equality have finite
ordered port sets, possibly of different sizes, and local linear codes over a field $F$. Write
$h$ for the sum of the local codimensions, and $D$ for the kernel of dual-check assembly.
Then $\dim C_{global}+h=|V|+\dim D$. The nominal dimension $|V|-h$ is exact, in the sense
$\dim C_{global}+h=|V|$, precisely when the only family of local dual words whose coefficients
cancel at every global variable is zero. The additive formulation remains valid when $h>|V|$.
Each local difference in $h$ is nonnegative by the ambient dimension bound.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§11.4, Lemma 11.4.3, p. 216: the source gives a lower bound for uniform binary checks. The
heterogeneous field-general dependency identity and equality criterion are proved here, rather
than attributed to that lemma. -/
theorem dimension_defect (p : (j : J) → P j → V) (C : (j : J) → LinearCode F (P j)) :
    let h : ℕ := ∑ j, (Fintype.card (P j) - finrank F (C j))
    finrank F (code p C) + h = Fintype.card V + finrank F (assembly p C).ker ∧
      (finrank F (code p C) + h = Fintype.card V ↔
        ∀ a, assembly p C a = 0 → a = 0) := by
  intro h
  have hr := (dual_eq_range p C).2
  have hk := (assembly p C).finrank_range_add_finrank_ker
  have hc j : finrank F (C j).dual = Fintype.card (P j) - finrank F (C j) := by
    have := finrank_add_finrank_dual (C j); omega
  rw [finrank_pi_fintype] at hk
  simp_rw [hc] at hk
  rw [show (∑ j, (Fintype.card (P j) - finrank F (C j))) = h from rfl] at hk
  have eqn : finrank F (code p C) + h = Fintype.card V + finrank F (assembly p C).ker := by omega
  refine ⟨eqn, ?_⟩
  rw [eqn, Nat.add_eq_left, Submodule.finrank_eq_zero, LinearMap.ker_eq_bot']

omit [Fintype J] [Fintype V] in
/-- **Global parity-check matrix from ordered local matrices.**
Over a field $F$, let check $j$ have finite port set $P_j$, local check matrix $H_j$ (rows
need not be independent), and port map $p_j$ into variables with decidable equality. Index a
global row by a pair $(j,b)$ consisting of a check and a row of its local matrix. Add the
coefficients of that row into the indicated global columns, summing whenever ports coincide.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§11.4, proof of Lemma 11.4.3, p. 216: the source counts constraints for the binary design bound.
This matrix over a field, with arbitrary local row presentations, is constructed here. -/
@[expose] def checkMatrix {B : J → Type*} (p : (j : J) → P j → V)
    (H : (j : J) → Matrix (B j) (P j) F) : Matrix (Sigma B) V F :=
  fun z ↦ ∑ i, Pi.single (p z.1 i) (H z.1 z.2 i)

/-- **The assembled matrix tests the local restrictions and has the global check rank.**
For finite variable, check, port and local row sets over a field $F$, with decidable variable
equality, let $p_j$ map check ports to variables and let $H_j$ be any local parity matrices.
The syndrome entry $(j,b)$ is exactly the $b$th local syndrome on the ordered view. Thus the
global kernel is the Tanner code with local kernels $C_j$, and the global matrix rank is
the dimension of the image of assembly from their intrinsic duals. This remains true when
some $H_j$ has dependent rows.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§11.4, Lemma 11.4.3, p. 216: the source bounds binary dimension by counting independent
constraints at each check. The entrywise syndrome and exact rank of an arbitrary field-valued
presentation are proved here. -/
theorem checkMatrix_spec {B : J → Type*} [∀ j, Finite (B j)] (p : (j : J) → P j → V)
    (H : (j : J) → Matrix (B j) (P j) F) :
    let C := fun j ↦ ofParityCheck (H j)
    (∀ (x : V → F) (j : J) (b : B j), syndrome (checkMatrix p H) x ⟨j, b⟩ =
      syndrome (H j) (x ∘ p j) b) ∧ ofParityCheck (checkMatrix p H) = code p C ∧
      (checkMatrix p H).rank = finrank F (assembly p C).range := by
  intro C
  let (j : J) : Fintype (B j) := Fintype.ofFinite _
  have hs (x : V → F) (j : J) (b : B j) : syndrome (checkMatrix p H) x ⟨j, b⟩ =
      syndrome (H j) (x ∘ p j) b := by
    change (∑ i, Pi.single (p j i) (H j b i)) ⬝ᵥ x = _
    simp_rw [sum_dotProduct, single_dotProduct]; rfl
  have hc : ofParityCheck (checkMatrix p H) = code p C := by
    ext x; rw [mem_ofParityCheck, code, Submodule.mem_iInf]
    constructor
    · intro hz j; apply mem_ofParityCheck.mpr; funext b; exact (hs x j b).symm.trans (congrFun hz _)
    · intro h; funext ⟨j, b⟩; exact (hs x j b).trans (congrFun (mem_ofParityCheck.mp (h j)) b)
  refine ⟨hs, hc, ?_⟩
  rw [← (dual_eq_range p C).1, ← hc, dual_ofParityCheck, finrank_ofGenerator]

private lemma row_nullity {I Q : Type*} [Fintype I] [Fintype Q] (A : Matrix I Q F) :
    A.rank + finrank F A.vecMulLinear.ker = Fintype.card I := by
  rw [← finrank_ofGenerator, ofGenerator, finrank_range_add_finrank_ker, finrank_pi]

omit [Fintype V] in
/-- **Separating local row redundancies from global dependencies.**
For a field $F$, finite variables with decidable equality, finite check, port and row sets,
and local parity-check matrices $H_j$ on ordered views $p_j$, the dimension of the full
space of row relations in the assembled matrix is the sum of two contributions: the kernel
dimension of intrinsic dual assembly for the local codes, and the sum of the row-relation
dimensions within the individual $H_j$. Redundant local presentations therefore do not change
the intrinsic dependency correction to the Tanner dimension.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§11.4, proof of Lemma 11.4.3, p. 216: its finite binary design bound counts independent local
constraints. The two contributions for arbitrary field-valued local matrices, which need not have
independent rows, are distinguished and proved here. -/
theorem presentation_defect [Finite V] {B : J → Type*} [∀ j, Fintype (B j)] (p : (j : J) → P j → V)
    (H : (j : J) → Matrix (B j) (P j) F) :
    finrank F (checkMatrix p H).vecMulLinear.ker =
      finrank F (assembly p (fun j ↦ ofParityCheck (H j))).ker +
        ∑ j, finrank F (H j).vecMulLinear.ker := by
  let C j := ofParityCheck (H j)
  let : Fintype V := Fintype.ofFinite _
  have h := row_nullity (checkMatrix p H)
  rw [Fintype.card_sigma, (checkMatrix_spec p H).2.2] at h
  have hr := (assembly p C).finrank_range_add_finrank_ker
  rw [finrank_pi_fintype] at hr
  have hj j : finrank F (C j).dual = (H j).rank := by
    dsimp only [C]; rw [dual_ofParityCheck, finrank_ofGenerator]
  simp_rw [hj] at hr
  have hs := sum_congr (s₁ := univ) rfl (fun j _ ↦ row_nullity (H j))
  rw [sum_add_distrib] at hs
  change finrank F (assembly p C).range + _ = _ at h
  change _ = finrank F (assembly p C).ker + _
  omega

/-- **Binary right-regular Tanner design bound.**
For $n$ binary variables, $m$ right checks with $d$ ordered ports each, and one local binary
linear code of dimension $\ell$, the global code has dimension at least $n-m(d-\ell)$.
The local difference is nonnegative; the displayed natural lower bound clips at zero if the
nominal design dimension is negative. No expansion or independence of the checks is assumed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§11.4, Lemma 11.4.3, p. 216, states this binary lower bound. Here it follows from the exact
field-general identity, with repeated ports permitted. -/
theorem binary_design {n m d : ℕ} (p : Fin m → Fin d → Fin n) (C : LinearCode (ZMod 2) (Fin d)) :
    n - m * (d - finrank (ZMod 2) C) ≤ finrank (ZMod 2) (code p (fun _ ↦ C)) := by
  have h := (dimension_defect p (fun _ ↦ C)).1
  simp only [Fintype.card_fin, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at h
  omega

/-- **The ordered incidence construction specializes to the binary graph parity code.**
Given a simple graph with decidable adjacency and finite variable and check subsets $L,R$,
take the ports at each $j\in R$ to be the adjacent variables in $L$, reading each once. Give
each such check the binary even-parity local code, including the empty view if it has no
neighbors. The resulting code on $L$ is the graph incidence parity-check code.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§11.4, Remark 11.4.2(3) and Lemma 11.4.3, p. 216: the source notes the binary parity
specialization and gives the regular design bound. The identification here with the incidence
matrix allows nonuniform right degrees. -/
theorem graph_parity {U : Type*} (G : SimpleGraph U) [DecidableRel G.Adj] (L R : Finset U) :
    let P (j : R) := {v : L // G.Adj (v : U) (j : U)}
    let p (j : R) (i : P j) := i.val
    code p (fun j ↦ ofParityCheck (fun (_ : Unit) (_ : P j) ↦ (1 : ZMod 2))) =
      expanderCode G L R := by
  intro P p; ext x
  rw [code, Submodule.mem_iInf, mem_expanderCode_iff]
  have he (j : R) : (∑ i : P j, x i.val) =
      ∑ v : L, if G.Adj (v : U) (j : U) then x v else 0 := by
    rw [← sum_filter]
    exact (sum_subtype (univ.filter fun v : L ↦ G.Adj (v : U) (j : U))
      (fun v ↦ by simp) x).symm
  constructor
  · intro h j
    have hh := congrFun (mem_ofParityCheck.mp (h j)) ()
    rw [← he]; simpa [syndrome, mulVec, dotProduct, p] using hh
  · intro h j; apply mem_ofParityCheck.mpr; funext b
    simpa [syndrome, mulVec, dotProduct, p] using (he j).trans (h j)

end Cslib.CodingTheory.TannerChecks
