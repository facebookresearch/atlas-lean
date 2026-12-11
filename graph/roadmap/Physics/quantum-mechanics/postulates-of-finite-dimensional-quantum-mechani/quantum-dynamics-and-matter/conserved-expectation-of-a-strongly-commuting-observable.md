# Conserved expectation of a strongly commuting observable

Let $H$ and $A$ be self-adjoint operators on a separable complex Hilbert space. Suppose that they commute strongly: every bounded Borel function of $H$ commutes with every bounded Borel function of $A$. For each real time $t$ put $U(t)=e^{-itH}$.

The evolution preserves the full domain of the observable, $U(t)D(A)=D(A)$. For $x\in D(A)$ one has

$$A U(t)x=U(t)Ax,\qquad \langle U(t)x,A U(t)x\rangle=\langle x,Ax\rangle.$$

Thus a unit vector in $D(A)$ has the same expectation of $A$ at every time. There is no need to assume $x\in D(H)$ or that either operator is bounded.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): self-adjointness includes equality of the adjoint domains, not just symmetry on a test space.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../Analysis/operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): bounded Borel functions of each self-adjoint operator are defined through its spectral resolution. Strong commutation is a condition on the two calculi, not just a formal commutator on a common core.

## Proof depends on

- [Spectral integration against a projection-valued measure](../../../../Analysis/operator-theory/spectral-theory/spectral-integration-against-a-pvm.md): fix $R=(A-iI)^{-1}$, a bounded function of $A$. Then $U(t)R=RU(t)$. For $x=Ry$ this places $U(t)x=RU(t)y$ in $D(A)$, and $AR=I+iR$ gives $AU(t)x=U(t)Ax$.
- [The unitary exponential of a self-adjoint operator](../../../../Analysis/operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md): apply the inclusion at $-t$ as well to get equality of domains. Since $U(t)$ is unitary, pairing its two images gives the original inner product.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=220), second edition, AMS Graduate Studies in Mathematics 157, §8.1, Theorem 8.1 (Noether), (8.7) and proof, p. 208. For the meaning of commutation and the expectation computation see §4.2, (4.26)–(4.29), pp. 137–138, and Lemma 4.5, p. 136.
