/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.DualNumberAllPositiveNativeExtLoss

/-!
# Genuine positive Ext matrix readouts and exact faithful loss

The original rank-two simple dual-number module has native noncommuting
nilpotent endomorphisms. A diagonal class built from the actual positive
self-extension remains nonzero and the two ordered target-coefficient actions
give that class and zero respectively. Exact faithful scalar restriction kills
the class; the original rank-two module is not projective.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.DualNumberPositiveExtMatrixReadouts

open MathlibExtTest.DualNumberNativeScalarRestrictionSequence
open MathlibExtTest.DualNumberAllPositiveNativeExtLoss

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- **The original matrix carrier is the rank-two simple dual-number module.**
For $k=\mathbb Z/2$, $R=k\ltimes k$ and quotient module $M=k$, let
$V=\operatorname{ModuleCat.of}(R,M\times M)$ with its original coordinate scalar action.

Source: derived here. -/
abbrev V : C := ModuleCat.of R (M × M)

/-- **The first native projection retains the original first simple coordinate.**
For $R=(\mathbb Z/2)\ltimes(\mathbb Z/2)$, $M=\mathbb Z/2$ and $V=M^2$,
let $p_1:V\to M$ be $(x,y)\mapsto x$.

Source: derived here. -/
def firstProjection : V ⟶ M := ModuleCat.ofHom (LinearMap.fst R M M)

/-- **The second native projection retains the original second simple coordinate.**
For $R=(\mathbb Z/2)\ltimes(\mathbb Z/2)$, quotient $M=\mathbb Z/2$ and
$V=M^2$, let $p_2:V\to M$ be $(x,y)\mapsto y$.

Source: derived here. -/
def secondProjection : V ⟶ M := ModuleCat.ofHom (LinearMap.snd R M M)

/-- **The first native inclusion places the original simple coordinate in the first slot.**
For $R=(\mathbb Z/2)\ltimes(\mathbb Z/2)$, $M=\mathbb Z/2$ and $V=M^2$,
let $j_1:M\to V$ be $x\mapsto(x,0)$.

Source: derived here. -/
def firstInclusion : M ⟶ V := ModuleCat.ofHom (LinearMap.inl R M M)

/-- **The second native inclusion places the original simple coordinate in the second slot.**
For $R=(\mathbb Z/2)\ltimes(\mathbb Z/2)$, quotient $M=\mathbb Z/2$ and
$V=M^2$, let $j_2:M\to V$ be $x\mapsto(0,x)$.

Source: derived here. -/
def secondInclusion : M ⟶ V := ModuleCat.ofHom (LinearMap.inr R M M)

private lemma first_inclusion_projection : firstInclusion ≫ firstProjection = 𝟙 M := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  rfl

/-- **The actual upper-right matrix endomorphism is the native coordinate composite.**
For $R=(\mathbb Z/2)\ltimes(\mathbb Z/2)$, quotient $M=\mathbb Z/2$ and
$V=M^2$, let $U=p_2;j_1:V\to V$, so $U(x,y)=(y,0)$.

Source: derived here. -/
def upperRight : V ⟶ V := secondProjection ≫ firstInclusion

/-- **The actual lower-left matrix endomorphism is the native coordinate composite.**
For $R=(\mathbb Z/2)\ltimes(\mathbb Z/2)$, quotient $M=\mathbb Z/2$ and
$V=M^2$, let $L=p_1;j_2:V\to V$, so $L(x,y)=(0,x)$.

Source: derived here. -/
def lowerLeft : V ⟶ V := firstProjection ≫ secondInclusion

private lemma first_inclusion_upper_zero : firstInclusion ≫ upperRight = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  rfl

private lemma first_inclusion_lower_upper :
    firstInclusion ≫ (lowerLeft ≫ upperRight) = firstInclusion := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  rfl

/-- **Both actual off-diagonal coefficient matrices are square zero and nonzero.**
For $R=(\mathbb Z/2)\ltimes(\mathbb Z/2)$, $M=\mathbb Z/2$, $V=M^2$,
$U(x,y)=(y,0)$ and $L(x,y)=(0,x)$, one has $U;U=L;L=0$ and $U,L\ne0$.
The nonzero values at $(0,1)$ and $(1,0)$ and the native coordinate composites
prove these controls on the original module.

Source: derived here. -/
lemma matrices_square_zero_nonzero :
    upperRight ≫ upperRight = 0 ∧ lowerLeft ≫ lowerLeft = 0 ∧
      upperRight ≠ 0 ∧ lowerLeft ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  · intro h
    have hx := congrArg (fun f : V ⟶ V => f ((0, 1) : M × M)) h
    exact (by decide : ((1, 0) : M × M) ≠ 0) hx
  · intro h
    have hx := congrArg (fun f : V ⟶ V => f ((1, 0) : M × M)) h
    exact (by decide : ((0, 1) : M × M) ≠ 0) hx

/-- **The actual off-diagonal coefficient matrices are noninvertible.**
For $R=(\mathbb Z/2)\ltimes(\mathbb Z/2)$ and quotient $V=(\mathbb Z/2)^2$,
the native nonzero
square-zero endomorphisms $U(x,y)=(y,0)$ and $L(x,y)=(0,x)$ are not isomorphisms.
An invertible matrix would be epic, and cancellation of its zero square would
make it zero, contradicting the proved native nonzero coordinate value.

Source: derived here. -/
lemma matrices_not_isIso : ¬ IsIso upperRight ∧ ¬ IsIso lowerLeft := by
  constructor
  · intro h
    letI := h
    apply matrices_square_zero_nonzero.2.2.1
    apply (cancel_epi upperRight).1
    rw [matrices_square_zero_nonzero.1, comp_zero]
  · intro h
    letI := h
    apply matrices_square_zero_nonzero.2.2.2
    apply (cancel_epi lowerLeft).1
    rw [matrices_square_zero_nonzero.2.1, comp_zero]

/-- **The actual off-diagonal coefficient matrices do not commute.**
For $R=(\mathbb Z/2)\ltimes(\mathbb Z/2)$, $M=\mathbb Z/2$ and $V=M^2$,
$U(x,y)=(y,0)$ and $L(x,y)=(0,x)$ satisfy $U;L\ne L;U$.
Their actual values at $(1,0)$ are $(0,0)$ and $(1,0)$ respectively.

Source: derived here. -/
lemma matrices_do_not_commute : upperRight ≫ lowerLeft ≠ lowerLeft ≫ upperRight := by
  intro h
  have hx := congrArg (fun f : V ⟶ V => f ((1, 0) : M × M)) h
  exact (by decide : (0 : M × M) ≠ (1, 0)) hx

/-- **The actual positive self-extension gives a diagonal rank-two Ext class.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, quotient $M=k$, $V=M^2$, and actual
$e_n\in\operatorname{Ext}^{n+1}_R(M,M)$ obtained from the original self-extension.
Define $d_n=\operatorname{mk}_0(p_1);e_n;\operatorname{mk}_0(j_1)$ in
$\operatorname{Ext}^{n+1}_R(V,V)$ using the original native projections and inclusions.
No expected Ext decomposition or nonzero class is supplied as a premise.

Source: derived here. -/
def diagonalClass (n : ℕ) : Abelian.Ext.{0} V V (n + 1) :=
  (Abelian.Ext.mk₀ firstProjection).comp
    ((positiveClass n).comp (Abelian.Ext.mk₀ firstInclusion) (add_zero (n + 1)))
      (zero_add (n + 1))

private lemma diagonalClass_postcomp (n : ℕ) (f : V ⟶ V) :
    (diagonalClass n).comp (Abelian.Ext.mk₀ f) (add_zero (n + 1)) =
      (Abelian.Ext.mk₀ firstProjection).comp
        ((positiveClass n).comp (Abelian.Ext.mk₀ (firstInclusion ≫ f)) (add_zero (n + 1)))
          (zero_add (n + 1)) := by
  dsimp [diagonalClass]
  rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.comp_assoc_of_third_deg_zero,
    Abelian.Ext.mk₀_comp_mk₀]

/-- **The original first-coordinate readout recovers every genuine positive class.**
For $k=\mathbb Z/2$, $R=k\ltimes k$, $M=k$, $V=M^2$, actual $e_n$ and
$d_n=\operatorname{mk}_0(p_1);e_n;\operatorname{mk}_0(j_1)$, one has
$\operatorname{mk}_0(j_1);d_n;\operatorname{mk}_0(p_1)=e_n$ for every $n\in\mathbb N$.
Native Yoneda associativity and $j_1;p_1=\mathrm{id}_M$ give the actual readout.

Source: derived here. -/
lemma diagonalClass_readout (n : ℕ) :
    ((Abelian.Ext.mk₀ firstInclusion).comp (diagonalClass n) (zero_add (n + 1))).comp
      (Abelian.Ext.mk₀ firstProjection) (add_zero (n + 1)) = positiveClass n := by
  dsimp [diagonalClass]
  rw [Abelian.Ext.mk₀_comp_mk₀_assoc, first_inclusion_projection, Abelian.Ext.mk₀_id_comp,
    Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀,
    first_inclusion_projection, Abelian.Ext.comp_mk₀_id]

/-- **Every actual diagonal rank-two positive class is nonzero.**
For $k=\mathbb Z/2$, $R=k\ltimes k$, quotient $M=k$, $V=M^2$ and
$S=(M\to^{(0,-)}R\to^{\mathrm{fst}}M)$, let $e_0=[S]$, $e_{n+1}=[S];e_n$
and $d_n=\operatorname{mk}_0(p_1);e_n;\operatorname{mk}_0(j_1)$, with
$p_1(x,y)=x$ and $j_1(x)=(x,0)$. Then $d_n\ne0$ for all $n\in\mathbb N$.
Its native first-coordinate readout is the proved nonzero original $e_n$.

Source: derived here. -/
lemma diagonalClass_ne_zero (n : ℕ) : diagonalClass n ≠ 0 := by
  intro h
  have hc := diagonalClass_readout n
  rw [h, Abelian.Ext.comp_zero, Abelian.Ext.zero_comp] at hc
  exact positiveClass_ne_zero n hc.symm

/-- **The actual ordered coefficient actions recover the original diagonal class.**
For $k=\mathbb Z/2$, $R=k\ltimes k$, quotient $M=k$, $V=M^2$ and
$S=(M\to^{(0,-)}R\to^{\mathrm{fst}}M)$, let $e_0=[S]$, $e_{n+1}=[S];e_n$ and
$d_n=\operatorname{mk}_0(p_1);e_n;\operatorname{mk}_0(j_1)$ with
$p_1(x,y)=x$, $j_1(x)=(x,0)$. For native
$L(x,y)=(0,x)$, $U(x,y)=(y,0)$, one has $(d_n;\operatorname{mk}_0(L));
\operatorname{mk}_0(U)=d_n$. The original coordinate identity $j_1;L;U=j_1$
and native Yoneda composition give this ordered readout.

Source: derived here. -/
lemma diagonalClass_lower_upper (n : ℕ) :
    ((diagonalClass n).comp (Abelian.Ext.mk₀ lowerLeft) (add_zero (n + 1))).comp
      (Abelian.Ext.mk₀ upperRight) (add_zero (n + 1)) = diagonalClass n := by
  rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀,
    diagonalClass_postcomp, first_inclusion_lower_upper]
  rfl

/-- **The opposite actual ordered coefficient actions kill the diagonal class.**
For $k=\mathbb Z/2$, $R=k\ltimes k$, quotient $M=k$, $V=M^2$ and
$S=(M\to^{(0,-)}R\to^{\mathrm{fst}}M)$, let $e_0=[S]$, $e_{n+1}=[S];e_n$ and
$d_n=\operatorname{mk}_0(p_1);e_n;\operatorname{mk}_0(j_1)$ with
$p_1(x,y)=x$, $j_1(x)=(x,0)$. For native
$U(x,y)=(y,0)$, $L(x,y)=(0,x)$, one has $(d_n;\operatorname{mk}_0(U));
\operatorname{mk}_0(L)=0$. The actual coordinate relation $j_1;U=0$ gives this
different ordered result; no commutativity of the coefficient operators is assumed.

Source: derived here. -/
lemma diagonalClass_upper_lower_zero (n : ℕ) :
    ((diagonalClass n).comp (Abelian.Ext.mk₀ upperRight) (add_zero (n + 1))).comp
      (Abelian.Ext.mk₀ lowerLeft) (add_zero (n + 1)) = 0 := by
  rw [diagonalClass_postcomp, first_inclusion_upper_zero, Abelian.Ext.mk₀_zero,
    Abelian.Ext.comp_zero, Abelian.Ext.comp_zero, Abelian.Ext.zero_comp]

/-- **The actual ordered coefficient readouts differ on every positive diagonal class.**
For $k=\mathbb Z/2$, $R=k\ltimes k$, quotient $M=k$, $V=M^2$ and original
$S=(M\to^{(0,-)}R\to^{\mathrm{fst}}M)$, put $e_0=[S]$, $e_{n+1}=[S];e_n$ and
$d_n=\operatorname{mk}_0(p_1);e_n;\operatorname{mk}_0(j_1)$ with
$p_1(x,y)=x$, $j_1(x)=(x,0)$. For native
off-diagonal $L,U$, the difference
$(d_n;\operatorname{mk}_0(L));\operatorname{mk}_0(U)
-(d_n;\operatorname{mk}_0(U));\operatorname{mk}_0(L)$ is nonzero for all $n\in\mathbb N$.
The first order equals the actual nonzero $d_n$ and the other equals zero.

Source: derived here. -/
lemma ordered_matrix_class_difference_ne_zero (n : ℕ) :
    ((diagonalClass n).comp (Abelian.Ext.mk₀ lowerLeft) (add_zero (n + 1))).comp
        (Abelian.Ext.mk₀ upperRight) (add_zero (n + 1)) -
      ((diagonalClass n).comp (Abelian.Ext.mk₀ upperRight) (add_zero (n + 1))).comp
        (Abelian.Ext.mk₀ lowerLeft) (add_zero (n + 1)) ≠ 0 := by
  rw [diagonalClass_lower_upper, diagonalClass_upper_lower_zero, sub_zero]
  exact diagonalClass_ne_zero n

/-- **The original rank-two simple module is not projective.**
For $R=(\mathbb Z/2)\ltimes(\mathbb Z/2)$, $M=\mathbb Z/2$ and $V=M^2$,
put $S=(M\to^{(0,-)}R\to^{\mathrm{fst}}M)$ and
$d_0=\operatorname{mk}_0(p_1);[S];\operatorname{mk}_0(j_1)$ with
$p_1(x,y)=x$, $j_1(x)=(x,0)$. Its actual nonzero value rules out
native projectivity of $V$, by the existing positive Ext vanishing theorem.

Source: derived here. -/
lemma V_not_projective : ¬ Projective V := by
  intro h
  letI := h
  exact diagonalClass_ne_zero 0 (Abelian.Ext.eq_zero_of_projective _)

private instance : scalarRestriction.Additive := by infer_instance
private instance : PreservesFiniteLimits scalarRestriction := by infer_instance
private instance : PreservesFiniteColimits scalarRestriction := by infer_instance
private instance : Projective (scalarRestriction.obj V) :=
  ModuleCat.projective_of_free (Module.Basis.ofVectorSpace k (scalarRestriction.obj V))

/-- **Actual exact faithful restriction kills the noncommuting matrix input in every positive
degree.**
For $k=\mathbb Z/2$, $R=k\ltimes k$, quotient $M=k$, original $V=M^2$ and
$S=(M\to^{(0,-)}R\to^{\mathrm{fst}}M)$, put $e_0=[S]$, $e_{n+1}=[S];e_n$ and
$d_n=\operatorname{mk}_0(p_1);e_n;\operatorname{mk}_0(j_1)$ with
$p_1(x,y)=x$, $j_1(x)=(x,0)$. For native exact faithful nonfull
$F=\operatorname{restrictScalars}(k\to R)$, one has
$\operatorname{Ext}(F)(d_n)=0$ for every $n\in\mathbb N$.
The actual target $F(V)$ is a vector space with its native basis, which earns
projectivity. Thus the native positive Ext vanishing theorem applies without
assuming projectivity of any mapped object as an input.

Source: derived here. -/
lemma scalarRestriction_diagonalClass_zero (n : ℕ) :
    ((diagonalClass n).mapExactFunctor scalarRestriction :
      Abelian.Ext.{0} (scalarRestriction.obj V) (scalarRestriction.obj V) (n + 1)) = 0 :=
  Abelian.Ext.eq_zero_of_projective _

/-- **Faithful scalar restriction retains the actual operator failure while losing its positive
Ext input.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, quotient $M=k$, $V=M^2$, original
$S=(M\to^{(0,-)}R\to^{\mathrm{fst}}M)$, $e_0=[S]$, $e_{n+1}=[S];e_n$ and
$d_n=\operatorname{mk}_0(p_1);e_n;\operatorname{mk}_0(j_1)$ with
$p_1(x,y)=x$, $j_1(x)=(x,0)$. For actual noncommuting
$U(x,y)=(y,0)$, $L(x,y)=(0,x)$ and native exact faithful
$F=\operatorname{restrictScalars}(k\to R)$,
For every $n\in\mathbb N$, $F(U);F(L)\ne F(L);F(U)$ and $d_n\ne0$, whereas
$\operatorname{Ext}(F)(d_n)=0$.
Native faithfulness reflects the original operator equality and the actual
projective target vector space kills the positive Ext class. No class-map
injectivity is inferred from faithfulness.

Source: derived here. -/
lemma faithful_operator_vs_class_readout (n : ℕ) :
    scalarRestriction.map upperRight ≫ scalarRestriction.map lowerLeft ≠
        scalarRestriction.map lowerLeft ≫ scalarRestriction.map upperRight ∧
      diagonalClass n ≠ 0 ∧
        ((diagonalClass n).mapExactFunctor scalarRestriction :
          Abelian.Ext.{0} (scalarRestriction.obj V) (scalarRestriction.obj V) (n + 1)) = 0 := by
  refine ⟨?_, diagonalClass_ne_zero n, scalarRestriction_diagonalClass_zero n⟩
  intro h
  haveI : scalarRestriction.Faithful := by infer_instance
  apply matrices_do_not_commute
  apply scalarRestriction.map_injective
  simpa only [Functor.map_comp] using h

end MathlibExtTest.DualNumberPositiveExtMatrixReadouts
