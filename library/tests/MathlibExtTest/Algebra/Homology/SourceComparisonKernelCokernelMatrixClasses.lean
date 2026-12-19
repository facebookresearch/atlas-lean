/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.SourceClassComparisonCokernel
public import MathlibExtTest.Algebra.Homology.NonflatKernelBlockMatrixTests

/-!
# Original noncommutative matrix classes in both comparison obstructions

Use the published zero-differential regular and two-coordinate complexes
for \(S=M_2(\mathbb Z/4)\) and their original homotopy retract. Its native
source projector defines a retract arrow with smaller map identity.

The original second-coordinate \(E_{12}\) class is nonzero in every integer
degree. It belongs to the actual full comparison kernel, and its original
full comparison cokernel class is also nonzero. The new kernel and cokernel
charts retain its zero smaller coordinate and original kernel coordinate.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.WeightedKernel CochainComplex.HomComplex
open SourceRetractMatrixClasses

namespace MathlibExtTest.SourceComparisonMatrixClasses

/-- **The actual matrix source coefficient ring is the native projector centralizer.**
Its projector is on the original larger zero-differential complex over
\(M_2(\mathbb Z/4)\), with the published native homotopy retract.

Set \(S=M_2( \mathbb Z/4)\) and \(C= \operatorname{ModuleCat}(S)\). Let \(K,P\) be the
original zero-differential cochain complexes with terms \(S,S \times S\), \(Q\) the native
homotopy quotient, \(r=(i,e):QK \hookrightarrow QP\) its first-coordinate retract, and \(p=i
\circ e\). The actual coefficient ring is \( \Lambda= \operatorname{Cent}\{p\} \subseteq
\operatorname{End}(QP)\), acting through \( \Lambda^{ \mathrm{op}}\).

The declared ring is exactly \( \Lambda=\{a \in \operatorname{End}(QP) \mid ap=pa\}\), with
its native ring operations.

Source: derived here.
-/
abbrev coefficientRing :=
  Subring.centralizer ({retractEndProjector (homotopyRetract S)} :
    Set (End ((HomotopyCategory.quotient (C S) (.up ℤ)).obj (P S))))

/-- **The original homotopy projector and smaller identity form an actual retract arrow.**
Both native arrow components use the original homotopy retract maps.
Their squares and retract identity follow from the original \(r i=1\),
written with ordinary mathematical composition.

Set \(S=M_2( \mathbb Z/4)\) and \(C= \operatorname{ModuleCat}(S)\). Let \(K,P\) be the
original zero-differential cochain complexes with terms \(S,S \times S\), \(Q\) the native
homotopy quotient, \(r=(i,e):QK \hookrightarrow QP\) its first-coordinate retract, and \(p=i
\circ e\). The actual coefficient ring is \( \Lambda= \operatorname{Cent}\{p\} \subseteq
\operatorname{End}(QP)\), acting through \( \Lambda^{ \mathrm{op}}\).

The declared native arrow retract is \(h: \operatorname{Arrow}(1_{QK}) \hookrightarrow
\operatorname{Arrow}(p)\), with inclusion \((i,i)\) and retraction \((e,e)\).

Source: derived here.
-/
def projectorArrow :
    RetractArrow (𝟙 ((HomotopyCategory.quotient (C S) (.up ℤ)).obj (K S)))
      (retractEndProjector (homotopyRetract S)).asHom := by
  let r := homotopyRetract S
  let i := Arrow.homMk r.i r.i (by
    change r.i ≫ (r.r ≫ r.i) = (𝟙 _) ≫ r.i
    rw [← Category.assoc, r.retract])
  let q := Arrow.homMk r.r r.r (by
    change r.r ≫ (𝟙 _) = (r.r ≫ r.i) ≫ r.r
    rw [Category.assoc, r.retract])
  exact
    { i := i
      r := q
      retract := by
        apply Arrow.hom_ext
        · change r.i ≫ r.r = 𝟙 _
          exact r.retract
        · change r.i ≫ r.r = 𝟙 _
          exact r.retract }

/-- **The actual projector retract arrow has the original source retract on each side.**
Both native component retracts retain the published maps exactly.

Set \(S=M_2( \mathbb Z/4)\) and \(C= \operatorname{ModuleCat}(S)\). Let \(K,P\) be the
original zero-differential cochain complexes with terms \(S,S \times S\), \(Q\) the native
homotopy quotient, \(r=(i,e):QK \hookrightarrow QP\) its first-coordinate retract, and \(p=i
\circ e\). The actual coefficient ring is \( \Lambda= \operatorname{Cent}\{p\} \subseteq
\operatorname{End}(QP)\), acting through \( \Lambda^{ \mathrm{op}}\).

Both component native retracts of this constructed arrow are the original \(r\): \(h_{
\mathrm{left}}=r=h_{ \mathrm{right}}\).

Source: derived here.
-/
theorem projectorArrow_retracts :
    projectorArrow.left = homotopyRetract S ∧ projectorArrow.right = homotopyRetract S :=
  ⟨rfl, rfl⟩

/-- **The original matrix centralizer gives the actual coefficient comparison square.**
The native End multiplication order turns the centralizer equality into
\(p\circ a=a\circ p\) for the original source projector and coefficient.

Set \(S=M_2( \mathbb Z/4)\) and \(C= \operatorname{ModuleCat}(S)\). Let \(K,P\) be the
original zero-differential cochain complexes with terms \(S,S \times S\), \(Q\) the native
homotopy quotient, \(r=(i,e):QK \hookrightarrow QP\) its first-coordinate retract, and \(p=i
\circ e\). The actual coefficient ring is \( \Lambda= \operatorname{Cent}\{p\} \subseteq
\operatorname{End}(QP)\), acting through \( \Lambda^{ \mathrm{op}}\).

For \(a \in \Lambda\), its underlying \( \underline a:QP \to QP\) satisfies the exact square
\(p \circ \underline a= \underline a \circ p\).

Source: derived here.
-/
theorem coefficient_projector_square (a : coefficientRing) :
    a.val.asHom ≫ (retractEndProjector (homotopyRetract S)).asHom =
      (retractEndProjector (homotopyRetract S)).asHom ≫ a.val.asHom := by
  have h := a.property (retractEndProjector (homotopyRetract S)) (by simp)
  exact congrArg End.asHom h

variable (n : ℤ)

/-- **The actual smaller original class comparison is identity in every degree.**
The smaller source arrow of the actual projector retract is identity, so
its original additive class chart returns the same smaller class.

Set \(S=M_2( \mathbb Z/4)\) and \(C= \operatorname{ModuleCat}(S)\). Let \(K,P\) be the
original zero-differential cochain complexes with terms \(S,S \times S\), \(Q\) the native
homotopy quotient, \(r=(i,e):QK \hookrightarrow QP\) its first-coordinate retract, and \(p=i
\circ e\). The actual coefficient ring is \( \Lambda= \operatorname{Cent}\{p\} \subseteq
\operatorname{End}(QP)\), acting through \( \Lambda^{ \mathrm{op}}\).

For \(n \in \mathbb Z\), write \(H_P^n= \operatorname{CohomologyClass}(P,K,n)\), \(H_K^n=
\operatorname{CohomologyClass}(K,K,n)\), \(R_n:H_P^n \to H_K^n\) for the original restriction,
\(D_n= \ker R_n\), and \(h=(1_{QK},p)\) for the actual projector retract arrow. Let
\(V_n=p^*\), \(U_n=1\), and \( \kappa_n=V_n|_{D_n}\) be its class comparison blocks. The
original row is \( \xi_n= \operatorname{rowClass}(0,E_{12},n)\); denote its constructed kernel
element by \( \ell_n\), its full quotient class by \(q_n=[ \xi_n]\), and the actual kernel and
cokernel charts by \( \Phi_n, \mathcal C_n\).

For \(x \in H_K^n\), the exact \( \Lambda^{ \mathrm{op}}\)-linear comparison is \(U_nx=x\).

Source: derived here.
-/
theorem smaller_comparison_identity (x : CohomologyClass (K S) (K S) n) :
    letI := smallerClassCoefficients (K S) (P S) (K S) n
      (homotopyRetract S) (RingHom.id coefficientRing)
    smallerClassComparison (K S) (P S) (K S) (P S) (K S) n projectorArrow
      (RingHom.id coefficientRing) (RingHom.id coefficientRing)
      (RingHom.id coefficientRing) coefficient_projector_square x = x := by
  letI := smallerClassCoefficients (K S) (P S) (K S) n
    (homotopyRetract S) (RingHom.id coefficientRing)
  apply (CohomologyClass.homAddEquiv (K S) (K S) n).injective
  rw [smallerClassComparison_chart]
  exact Category.id_comp _

/-- **The original projector comparison kills every original class restriction-kernel element.**
For \(R\xi=0\), the zero-weight source projector acts by zero on the
actual original chart in every integer degree.

Set \(S=M_2( \mathbb Z/4)\) and \(C= \operatorname{ModuleCat}(S)\). Let \(K,P\) be the
original zero-differential cochain complexes with terms \(S,S \times S\), \(Q\) the native
homotopy quotient, \(r=(i,e):QK \hookrightarrow QP\) its first-coordinate retract, and \(p=i
\circ e\). The actual coefficient ring is \( \Lambda= \operatorname{Cent}\{p\} \subseteq
\operatorname{End}(QP)\), acting through \( \Lambda^{ \mathrm{op}}\).

For \(n \in \mathbb Z\), write \(H_P^n= \operatorname{CohomologyClass}(P,K,n)\), \(H_K^n=
\operatorname{CohomologyClass}(K,K,n)\), \(R_n:H_P^n \to H_K^n\) for the original restriction,
\(D_n= \ker R_n\), and \(h=(1_{QK},p)\) for the actual projector retract arrow. Let
\(V_n=p^*\), \(U_n=1\), and \( \kappa_n=V_n|_{D_n}\) be its class comparison blocks. The
original row is \( \xi_n= \operatorname{rowClass}(0,E_{12},n)\); denote its constructed kernel
element by \( \ell_n\), its full quotient class by \(q_n=[ \xi_n]\), and the actual kernel and
cokernel charts by \( \Phi_n, \mathcal C_n\).

For the original \( \xi \in H_P^n\), the literal implication is \(R_n \xi=0 \Rightarrow V_n
\xi=0\).

Source: derived here.
-/
theorem projector_comparison_kernel_zero (x : CohomologyClass (P S) (K S) n) :
    letI := smallerClassCoefficients (K S) (P S) (K S) n
      (homotopyRetract S) (RingHom.id coefficientRing)
    letI := largerClassCoefficients (K S) (P S) (K S) n
      (homotopyRetract S) (RingHom.id coefficientRing)
    restrictClassCoefficients (K S) (P S) (K S) n
        (homotopyRetract S) (RingHom.id coefficientRing) x = 0 →
      largerClassComparison (K S) (P S) (K S) (P S) (K S) n projectorArrow
        (RingHom.id coefficientRing) (RingHom.id coefficientRing)
        (RingHom.id coefficientRing) coefficient_projector_square x = 0 := by
  letI := smallerClassCoefficients (K S) (P S) (K S) n
    (homotopyRetract S) (RingHom.id coefficientRing)
  letI := largerClassCoefficients (K S) (P S) (K S) n
    (homotopyRetract S) (RingHom.id coefficientRing)
  intro hx
  apply (CohomologyClass.homAddEquiv (P S) (K S) n).injective
  rw [largerClassComparison_chart, map_zero]
  have h := weightedSourceClassKernel_chart (K S) (P S) (K S) n
    (homotopyRetract S) (RingHom.id coefficientRing) (0 : ℤ)
    (retractEndProjector (homotopyRetract S)).asHom
    (by simp only [zero_smul, add_zero]) ⟨x, hx⟩
  simpa only [zero_smul] using h

/-- **The nonzero original matrix row gives an actual full comparison kernel element.**
The original class \((0,E_{12})\) has zero smaller restriction. The actual
native source projector therefore kills it, while its original class is nonzero.

Set \(S=M_2( \mathbb Z/4)\) and \(C= \operatorname{ModuleCat}(S)\). Let \(K,P\) be the
original zero-differential cochain complexes with terms \(S,S \times S\), \(Q\) the native
homotopy quotient, \(r=(i,e):QK \hookrightarrow QP\) its first-coordinate retract, and \(p=i
\circ e\). The actual coefficient ring is \( \Lambda= \operatorname{Cent}\{p\} \subseteq
\operatorname{End}(QP)\), acting through \( \Lambda^{ \mathrm{op}}\).

For \(n \in \mathbb Z\), write \(H_P^n= \operatorname{CohomologyClass}(P,K,n)\), \(H_K^n=
\operatorname{CohomologyClass}(K,K,n)\), \(R_n:H_P^n \to H_K^n\) for the original restriction,
\(D_n= \ker R_n\), and \(h=(1_{QK},p)\) for the actual projector retract arrow. Let
\(V_n=p^*\), \(U_n=1\), and \( \kappa_n=V_n|_{D_n}\) be its class comparison blocks. The
original row is \( \xi_n= \operatorname{rowClass}(0,E_{12},n)\); denote its constructed kernel
element by \( \ell_n\), its full quotient class by \(q_n=[ \xi_n]\), and the actual kernel and
cokernel charts by \( \Phi_n, \mathcal C_n\).

The declared original kernel element is \( \ell_n=( \xi_n,V_n \xi_n=0) \in \ker V_n\),
retaining underlying class \( \xi_n\).

Source: derived here.
-/
def lostKernel :
    letI := smallerClassCoefficients (K S) (P S) (K S) n
      (homotopyRetract S) (RingHom.id coefficientRing)
    letI := largerClassCoefficients (K S) (P S) (K S) n
      (homotopyRetract S) (RingHom.id coefficientRing)
    (largerClassComparison (K S) (P S) (K S) (P S) (K S) n projectorArrow
      (RingHom.id coefficientRing) (RingHom.id coefficientRing)
      (RingHom.id coefficientRing) coefficient_projector_square).ker := by
  letI := smallerClassCoefficients (K S) (P S) (K S) n
    (homotopyRetract S) (RingHom.id coefficientRing)
  letI := largerClassCoefficients (K S) (P S) (K S) n
    (homotopyRetract S) (RingHom.id coefficientRing)
  exact ⟨rowClass (0 : S) E12 n,
    projector_comparison_kernel_zero n _ (matrix_row_kernel n).2⟩

/-- **The actual original full comparison kernel element is nonzero.**
Its underlying class is the published nonzero original second matrix row,
in the same integer degree and original cohomology class group.

Set \(S=M_2( \mathbb Z/4)\) and \(C= \operatorname{ModuleCat}(S)\). Let \(K,P\) be the
original zero-differential cochain complexes with terms \(S,S \times S\), \(Q\) the native
homotopy quotient, \(r=(i,e):QK \hookrightarrow QP\) its first-coordinate retract, and \(p=i
\circ e\). The actual coefficient ring is \( \Lambda= \operatorname{Cent}\{p\} \subseteq
\operatorname{End}(QP)\), acting through \( \Lambda^{ \mathrm{op}}\).

For \(n \in \mathbb Z\), write \(H_P^n= \operatorname{CohomologyClass}(P,K,n)\), \(H_K^n=
\operatorname{CohomologyClass}(K,K,n)\), \(R_n:H_P^n \to H_K^n\) for the original restriction,
\(D_n= \ker R_n\), and \(h=(1_{QK},p)\) for the actual projector retract arrow. Let
\(V_n=p^*\), \(U_n=1\), and \( \kappa_n=V_n|_{D_n}\) be its class comparison blocks. The
original row is \( \xi_n= \operatorname{rowClass}(0,E_{12},n)\); denote its constructed kernel
element by \( \ell_n\), its full quotient class by \(q_n=[ \xi_n]\), and the actual kernel and
cokernel charts by \( \Phi_n, \mathcal C_n\).

The literal nonzero assertion is \( \ell_n \ne0\) in the original \( \Lambda^{
\mathrm{op}}\)-module \( \ker V_n\).

Source: derived here.
-/
theorem lostKernel_ne_zero :
    letI := smallerClassCoefficients (K S) (P S) (K S) n
      (homotopyRetract S) (RingHom.id coefficientRing)
    letI := largerClassCoefficients (K S) (P S) (K S) n
      (homotopyRetract S) (RingHom.id coefficientRing)
    lostKernel n ≠ 0 := by
  letI := smallerClassCoefficients (K S) (P S) (K S) n
    (homotopyRetract S) (RingHom.id coefficientRing)
  letI := largerClassCoefficients (K S) (P S) (K S) n
    (homotopyRetract S) (RingHom.id coefficientRing)
  intro h
  exact (matrix_row_kernel n).1 (congrArg Subtype.val h)

/-- **The actual kernel equivalence retains both original matrix coordinates.**
Its smaller coordinate is zero. The underlying class of its second
kernel-block coordinate is the original nonzero \((0,E_{12})\) row class.

Set \(S=M_2( \mathbb Z/4)\) and \(C= \operatorname{ModuleCat}(S)\). Let \(K,P\) be the
original zero-differential cochain complexes with terms \(S,S \times S\), \(Q\) the native
homotopy quotient, \(r=(i,e):QK \hookrightarrow QP\) its first-coordinate retract, and \(p=i
\circ e\). The actual coefficient ring is \( \Lambda= \operatorname{Cent}\{p\} \subseteq
\operatorname{End}(QP)\), acting through \( \Lambda^{ \mathrm{op}}\).

For \(n \in \mathbb Z\), write \(H_P^n= \operatorname{CohomologyClass}(P,K,n)\), \(H_K^n=
\operatorname{CohomologyClass}(K,K,n)\), \(R_n:H_P^n \to H_K^n\) for the original restriction,
\(D_n= \ker R_n\), and \(h=(1_{QK},p)\) for the actual projector retract arrow. Let
\(V_n=p^*\), \(U_n=1\), and \( \kappa_n=V_n|_{D_n}\) be its class comparison blocks. The
original row is \( \xi_n= \operatorname{rowClass}(0,E_{12},n)\); denote its constructed kernel
element by \( \ell_n\), its full quotient class by \(q_n=[ \xi_n]\), and the actual kernel and
cokernel charts by \( \Phi_n, \mathcal C_n\).

The original coordinates satisfy \( \underline{( \Phi_n \ell_n)_1}=0\) and \( \underline{
\underline{( \Phi_n \ell_n)_2}}= \xi_n \in H_P^n\). The second formula forgets both nested
kernel memberships.

Source: derived here.
-/
theorem lostKernel_coordinates :
    letI := smallerClassCoefficients (K S) (P S) (K S) n
      (homotopyRetract S) (RingHom.id coefficientRing)
    letI := largerClassCoefficients (K S) (P S) (K S) n
      (homotopyRetract S) (RingHom.id coefficientRing)
    (classComparisonKernelEquiv (K S) (P S) (K S) (K S) (P S) n projectorArrow
        (RingHom.id coefficientRing) (RingHom.id coefficientRing)
        (RingHom.id coefficientRing) coefficient_projector_square (lostKernel n)).1.val = 0 ∧
      ((classComparisonKernelEquiv (K S) (P S) (K S) (K S) (P S) n projectorArrow
        (RingHom.id coefficientRing) (RingHom.id coefficientRing)
        (RingHom.id coefficientRing) coefficient_projector_square (lostKernel n)).2.val).val =
          rowClass (0 : S) E12 n := by
  letI := smallerClassCoefficients (K S) (P S) (K S) n
    (homotopyRetract S) (RingHom.id coefficientRing)
  letI := largerClassCoefficients (K S) (P S) (K S) n
    (homotopyRetract S) (RingHom.id coefficientRing)
  constructor
  · rw [classComparisonKernelEquiv_fst]
    exact (matrix_row_kernel n).2
  · rw [classComparisonKernelEquiv_snd]
    change (classKernelPart (K S) (P S) (K S) n (homotopyRetract S)
      (RingHom.id coefficientRing) (rowClass (0 : S) E12 n)).val = _
    rw [classKernelPart_val, (matrix_row_kernel n).2, map_zero, sub_zero]

/-- **The same original matrix row lies outside the actual full comparison range.**
If it were the projector comparison of a class, its zero smaller coordinate
would force that preimage into the original source restriction kernel.
The actual projector kills this kernel, contradicting the original nonzero row.

Set \(S=M_2( \mathbb Z/4)\) and \(C= \operatorname{ModuleCat}(S)\). Let \(K,P\) be the
original zero-differential cochain complexes with terms \(S,S \times S\), \(Q\) the native
homotopy quotient, \(r=(i,e):QK \hookrightarrow QP\) its first-coordinate retract, and \(p=i
\circ e\). The actual coefficient ring is \( \Lambda= \operatorname{Cent}\{p\} \subseteq
\operatorname{End}(QP)\), acting through \( \Lambda^{ \mathrm{op}}\).

For \(n \in \mathbb Z\), write \(H_P^n= \operatorname{CohomologyClass}(P,K,n)\), \(H_K^n=
\operatorname{CohomologyClass}(K,K,n)\), \(R_n:H_P^n \to H_K^n\) for the original restriction,
\(D_n= \ker R_n\), and \(h=(1_{QK},p)\) for the actual projector retract arrow. Let
\(V_n=p^*\), \(U_n=1\), and \( \kappa_n=V_n|_{D_n}\) be its class comparison blocks. The
original row is \( \xi_n= \operatorname{rowClass}(0,E_{12},n)\); denote its constructed kernel
element by \( \ell_n\), its full quotient class by \(q_n=[ \xi_n]\), and the actual kernel and
cokernel charts by \( \Phi_n, \mathcal C_n\).

The literal range obstruction is \( \xi_n \notin \operatorname{im}V_n \subseteq H_P^n\).

Source: derived here.
-/
theorem lostClass_not_range :
    letI := smallerClassCoefficients (K S) (P S) (K S) n
      (homotopyRetract S) (RingHom.id coefficientRing)
    letI := largerClassCoefficients (K S) (P S) (K S) n
      (homotopyRetract S) (RingHom.id coefficientRing)
    rowClass (0 : S) E12 n ∉
      (largerClassComparison (K S) (P S) (K S) (P S) (K S) n projectorArrow
        (RingHom.id coefficientRing) (RingHom.id coefficientRing)
        (RingHom.id coefficientRing) coefficient_projector_square).range := by
  letI := smallerClassCoefficients (K S) (P S) (K S) n
    (homotopyRetract S) (RingHom.id coefficientRing)
  letI := largerClassCoefficients (K S) (P S) (K S) n
    (homotopyRetract S) (RingHom.id coefficientRing)
  rintro ⟨x, hx⟩
  have h := congrArg
    (restrictClassCoefficients (K S) (P S) (K S) n
      (homotopyRetract S) (RingHom.id coefficientRing)) hx
  have e := congrArg (fun t => t x)
    (restrictClassCoefficients_comparison (K S) (P S) (K S) (P S) (K S) n projectorArrow
      (RingHom.id coefficientRing) (RingHom.id coefficientRing)
      (RingHom.id coefficientRing) coefficient_projector_square)
  rw [smaller_comparison_identity] at e
  rw [(matrix_row_kernel n).2] at h
  have hz : restrictClassCoefficients (K S) (P S) (K S) n
      (homotopyRetract S) (RingHom.id coefficientRing) x = 0 := e.symm.trans h
  exact (matrix_row_kernel n).1
    (hx.symm.trans (projector_comparison_kernel_zero n x hz))

/-- **The original matrix row defines a nonzero actual full comparison cokernel class.**
Take its native quotient by the actual projector comparison range. Its
nonzero value follows from the just-proved original range obstruction.

Set \(S=M_2( \mathbb Z/4)\) and \(C= \operatorname{ModuleCat}(S)\). Let \(K,P\) be the
original zero-differential cochain complexes with terms \(S,S \times S\), \(Q\) the native
homotopy quotient, \(r=(i,e):QK \hookrightarrow QP\) its first-coordinate retract, and \(p=i
\circ e\). The actual coefficient ring is \( \Lambda= \operatorname{Cent}\{p\} \subseteq
\operatorname{End}(QP)\), acting through \( \Lambda^{ \mathrm{op}}\).

For \(n \in \mathbb Z\), write \(H_P^n= \operatorname{CohomologyClass}(P,K,n)\), \(H_K^n=
\operatorname{CohomologyClass}(K,K,n)\), \(R_n:H_P^n \to H_K^n\) for the original restriction,
\(D_n= \ker R_n\), and \(h=(1_{QK},p)\) for the actual projector retract arrow. Let
\(V_n=p^*\), \(U_n=1\), and \( \kappa_n=V_n|_{D_n}\) be its class comparison blocks. The
original row is \( \xi_n= \operatorname{rowClass}(0,E_{12},n)\); denote its constructed kernel
element by \( \ell_n\), its full quotient class by \(q_n=[ \xi_n]\), and the actual kernel and
cokernel charts by \( \Phi_n, \mathcal C_n\).

The declared original quotient element is \(q_n=[ \xi_n] \in H_P^n/ \operatorname{im}V_n\),
with the actual quotient module structure.

Source: derived here.
-/
def lostCokernel :
    letI := smallerClassCoefficients (K S) (P S) (K S) n
      (homotopyRetract S) (RingHom.id coefficientRing)
    letI := largerClassCoefficients (K S) (P S) (K S) n
      (homotopyRetract S) (RingHom.id coefficientRing)
    CohomologyClass (P S) (K S) n ⧸
      (largerClassComparison (K S) (P S) (K S) (P S) (K S) n projectorArrow
        (RingHom.id coefficientRing) (RingHom.id coefficientRing)
        (RingHom.id coefficientRing) coefficient_projector_square).range := by
  letI := smallerClassCoefficients (K S) (P S) (K S) n
    (homotopyRetract S) (RingHom.id coefficientRing)
  letI := largerClassCoefficients (K S) (P S) (K S) n
    (homotopyRetract S) (RingHom.id coefficientRing)
  exact Submodule.Quotient.mk (rowClass (0 : S) E12 n)

/-- **The actual original full comparison cokernel class is nonzero in every degree.**
The original nonzero matrix row is outside the actual comparison range.
Native quotient-zero membership therefore proves nonzero cokernel class.

Set \(S=M_2( \mathbb Z/4)\) and \(C= \operatorname{ModuleCat}(S)\). Let \(K,P\) be the
original zero-differential cochain complexes with terms \(S,S \times S\), \(Q\) the native
homotopy quotient, \(r=(i,e):QK \hookrightarrow QP\) its first-coordinate retract, and \(p=i
\circ e\). The actual coefficient ring is \( \Lambda= \operatorname{Cent}\{p\} \subseteq
\operatorname{End}(QP)\), acting through \( \Lambda^{ \mathrm{op}}\).

For \(n \in \mathbb Z\), write \(H_P^n= \operatorname{CohomologyClass}(P,K,n)\), \(H_K^n=
\operatorname{CohomologyClass}(K,K,n)\), \(R_n:H_P^n \to H_K^n\) for the original restriction,
\(D_n= \ker R_n\), and \(h=(1_{QK},p)\) for the actual projector retract arrow. Let
\(V_n=p^*\), \(U_n=1\), and \( \kappa_n=V_n|_{D_n}\) be its class comparison blocks. The
original row is \( \xi_n= \operatorname{rowClass}(0,E_{12},n)\); denote its constructed kernel
element by \( \ell_n\), its full quotient class by \(q_n=[ \xi_n]\), and the actual kernel and
cokernel charts by \( \Phi_n, \mathcal C_n\).

The literal nonzero assertion is \(q_n \ne0\) in the original full comparison cokernel
\(H_P^n/ \operatorname{im}V_n\).

Source: derived here.
-/
theorem lostCokernel_ne_zero :
    letI := smallerClassCoefficients (K S) (P S) (K S) n
      (homotopyRetract S) (RingHom.id coefficientRing)
    letI := largerClassCoefficients (K S) (P S) (K S) n
      (homotopyRetract S) (RingHom.id coefficientRing)
    lostCokernel n ≠ 0 := by
  letI := smallerClassCoefficients (K S) (P S) (K S) n
    (homotopyRetract S) (RingHom.id coefficientRing)
  letI := largerClassCoefficients (K S) (P S) (K S) n
    (homotopyRetract S) (RingHom.id coefficientRing)
  intro h
  exact lostClass_not_range n (Submodule.Quotient.mk_eq_zero.mp h)

/-- **The actual class cokernel chart retains a zero smaller and nonzero kernel quotient.**
The original matrix row has zero smaller restriction. Its actual full
cokernel class is nonzero, so the original block quotient chart has a
nonzero second coordinate in every integer degree.

Set \(S=M_2( \mathbb Z/4)\) and \(C= \operatorname{ModuleCat}(S)\). Let \(K,P\) be the
original zero-differential cochain complexes with terms \(S,S \times S\), \(Q\) the native
homotopy quotient, \(r=(i,e):QK \hookrightarrow QP\) its first-coordinate retract, and \(p=i
\circ e\). The actual coefficient ring is \( \Lambda= \operatorname{Cent}\{p\} \subseteq
\operatorname{End}(QP)\), acting through \( \Lambda^{ \mathrm{op}}\).

For \(n \in \mathbb Z\), write \(H_P^n= \operatorname{CohomologyClass}(P,K,n)\), \(H_K^n=
\operatorname{CohomologyClass}(K,K,n)\), \(R_n:H_P^n \to H_K^n\) for the original restriction,
\(D_n= \ker R_n\), and \(h=(1_{QK},p)\) for the actual projector retract arrow. Let
\(V_n=p^*\), \(U_n=1\), and \( \kappa_n=V_n|_{D_n}\) be its class comparison blocks. The
original row is \( \xi_n= \operatorname{rowClass}(0,E_{12},n)\); denote its constructed kernel
element by \( \ell_n\), its full quotient class by \(q_n=[ \xi_n]\), and the actual kernel and
cokernel charts by \( \Phi_n, \mathcal C_n\).

The actual block quotient coordinates satisfy \(( \mathcal C_nq_n)_1=0\) and \(( \mathcal
C_nq_n)_2 \ne0 \in D_n/ \operatorname{im} \kappa_n\).

Source: derived here.
-/
theorem lostCokernel_coordinates :
    letI := smallerClassCoefficients (K S) (P S) (K S) n
      (homotopyRetract S) (RingHom.id coefficientRing)
    letI := largerClassCoefficients (K S) (P S) (K S) n
      (homotopyRetract S) (RingHom.id coefficientRing)
    (classComparisonCokernelEquiv (K S) (P S) (K S) (K S) (P S) n projectorArrow
        (RingHom.id coefficientRing) (RingHom.id coefficientRing)
        (RingHom.id coefficientRing) coefficient_projector_square (lostCokernel n)).1 = 0 ∧
      (classComparisonCokernelEquiv (K S) (P S) (K S) (K S) (P S) n projectorArrow
        (RingHom.id coefficientRing) (RingHom.id coefficientRing)
        (RingHom.id coefficientRing) coefficient_projector_square (lostCokernel n)).2 ≠ 0 := by
  letI := smallerClassCoefficients (K S) (P S) (K S) n
    (homotopyRetract S) (RingHom.id coefficientRing)
  letI := largerClassCoefficients (K S) (P S) (K S) n
    (homotopyRetract S) (RingHom.id coefficientRing)
  let e := classComparisonCokernelEquiv (K S) (P S) (K S) (K S) (P S) n projectorArrow
    (RingHom.id coefficientRing) (RingHom.id coefficientRing)
    (RingHom.id coefficientRing) coefficient_projector_square
  have h₁ : (e (lostCokernel n)).1 = 0 := by
    change (e (Submodule.Quotient.mk (rowClass (0 : S) E12 n))).1 = 0
    rw [classComparisonCokernelEquiv_mk, (matrix_row_kernel n).2,
      Submodule.Quotient.mk_zero]
  refine ⟨h₁, ?_⟩
  intro h₂
  apply lostCokernel_ne_zero n
  apply e.injective
  rw [map_zero]
  exact Prod.ext h₁ h₂

end MathlibExtTest.SourceComparisonMatrixClasses
