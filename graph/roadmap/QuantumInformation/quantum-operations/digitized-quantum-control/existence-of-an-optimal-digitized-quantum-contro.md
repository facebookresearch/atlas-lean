# Existence of an optimal digitized quantum control policy is undecidable

No algorithm decides, for a digitized quantum control problem with finitely many control maps applicable in any order and any number of times, whether some finite control policy steers the system to the optimum of a given observable, even within any accuracy below one; this holds already for multimode bosonic systems with displacement controls.

**Digitized quantum control.** The state of the system is a density operator $\hat\rho$ on a Hilbert space (positive, trace class, of trace $1$; a [density matrix](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md) in finite dimension, while the bosonic family below lives on an infinite-dimensional Fock space). Each of finitely many controls $i = 1, \dots, N$ acts by a Kraus map $\Phi_i[\hat\rho] = \sum_j \hat{K}_{i,j} \hat\rho \hat{K}_{i,j}^\dagger$ with $\sum_j \hat{K}_{i,j}^\dagger \hat{K}_{i,j} = \mathbb{I}$, a trace-preserving [completely positive map](../../../Analysis/operator-algebras/completely-positive-maps-and-kraus-families/completely-positive-maps/completely-positive-map.md). A *control policy* is a finite integer sequence $\mathbf{p} = (p_1, \dots, p_P)$ from a set of accessible policies, and it produces $\hat\rho(\mathbf{p}) = \Phi_{p_P} \cdots \Phi_{p_1}[\hat\rho_0]$. For an observable $\hat{O}$ whose largest eigenvalue is normalized to $0$, the objective is the expectation value $J_{\hat O}(\mathbf{p}) = \operatorname{Tr}(\hat{O}\hat\rho(\mathbf{p}))$ (for a finite-dimensional system, the [expectation value](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/expectation-value.md) of the observable), and a policy is optimal if $J_{\hat O}(\mathbf{p}) = 0$.

**The bosonic family.** On $n$ bosonic modes with annihilation operators $\hat{a}_1, \dots, \hat{a}_n$, take the vacuum $\hat\rho_0 = |0, \dots, 0\rangle\langle 0, \dots, 0|$, the displacement controls $\Phi_l[\hat\rho] = \hat{D}_l \hat\rho \hat{D}_l^\dagger$ with $\hat{D}_l = \exp(\hat{a}_l^\dagger - \hat{a}_l)$, $l = 1, \dots, n$, policies of arbitrary finite length, and, for a nonconstant polynomial $D \in \mathbb{Z}[x_1, \dots, x_n]$ with $n \ge 1$, the observable $\hat{O} = -D(\hat{a}_1, \dots, \hat{a}_n)^\dagger D(\hat{a}_1, \dots, \hat{a}_n)$. An instance of this family is given by $n$ and the integer coefficients of $D$; for nonconstant $D$ the largest eigenvalue of $\hat O$ is $0$, attained at the coherent state of a complex zero of $D$; along every policy the state is a coherent state, on which $J_{\hat O}$ is finite.

**Theorem (Bondar and Pechen).** The Diophantine equation $D(x_1, \dots, x_n) = 0$ has a solution in nonnegative integers if and only if the bosonic control problem above has a policy with $J_{\hat O}(\mathbf{p}) = 0$, and, for any fixed $0 < \varepsilon < 1$, if and only if it has a policy with $J_{\hat O}(\mathbf{p}) \ge -\varepsilon$. (The source states Theorem 1 with "if"; the converse follows from the discussion of the source after it: the displacement $\hat D_l$ shifts the $l$-th amplitude of a coherent state by $1$, so the reachable states are the coherent states $|x_1, \dots, x_n\rangle$ with nonnegative integer amplitudes, and among these the maximum $0$ is reached exactly at those with $D(x_1, \dots, x_n) = 0$.) Consequently no algorithm decides, given $n$ and the coefficients of $D$, whether the bosonic control problem has an optimal control policy, or an $\varepsilon$-optimal one for small enough $\varepsilon$.


## Depends on

- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Completely positive map between operator systems](../../../Analysis/operator-algebras/completely-positive-maps-and-kraus-families/completely-positive-maps/completely-positive-map.md)
- [Expectation value of an observable](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/expectation-value.md)
- [Coherent state in the Fock space](../../../Analysis/complex-analysis/analytic-function-spaces/fock-space/fock-coherent.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [The halting problem is undecidable by multi-stack machines](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)
- [Diophantine equations as bosonic digitized control](diophantine-equations-as-bosonic-digitized-control.md)

## Remarks

The source also notes that with finitely many digitized controls exact optimality may be unattainable by every finite policy (Theorem 2 of the Methods), while for a finite-dimensional system there is a finite set of controls (a universally optimal Kraus map together with a universal gate set) such that, for every initial state, observable $\hat O$ and value $J_0$ between its extreme eigenvalues, some finite policy gives $\lvert J_{\hat O} - J_0\rvert < \epsilon$ (Theorem 3 of the Methods, for an $n$-dimensional quantum system, through the Solovay–Kitaev theorem in $SU(n)$).

The source further asserts that preparing a target state is uncomputable as well, arguing that maximizing an expectation value is a special case of steering to the projector onto a top eigenvector of $\hat O$. It states no target-state decision problem with its instances and encoding, and for the bosonic family the top eigenspace of $\hat O$ need not be one-dimensional: it contains the coherent state at every complex zero of $D$, and it can contain other vectors. For $D = x_1$ in one mode it is spanned by the vacuum, while for $D = x_1^2$ it also contains the number state $|1\rangle$, which is not coherent. So this assertion is reported here and not part of the theorem.

## Expansion

- Prove that for every policy $\mathbf{p}$ of the bosonic control problem, $J_{\hat O}(\mathbf{p})$ is a nonpositive integer (stated without proof in Bondar and Pechen, 2020, arXiv:1907.10082v2, paragraph on $\varepsilon$-accuracy after Theorem 1).

## Sources

- D. I. Bondar and A. N. Pechen, "Uncomputability and complexity of quantum control", *Scientific Reports* 10, 2020, article 1195, doi:10.1038/s41598-019-56804-1; read in arXiv:1907.10082v2, whose numbering is used: the definition of digitized quantum control, Theorem 1 (the reduction of Diophantine equations to multimode coherent-state control) with the paragraph on $\varepsilon$-accuracy before it and the discussion after it, the section "Uncomputability and complexity of digitized quantum control", and Theorems 2 and 3 of the Methods section.
- arXiv:1907.10082v2 (2020), read; published as D. I. Bondar and A. N. Pechen, *Scientific Reports* 10 (2020), article 1195.
