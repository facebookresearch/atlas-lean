# Pauli weight in binary XZ coordinates

**Lemma (Kitaev, arXiv §1, p. 4; Dennis et al., arXiv §III.A, p. 5).** Let $n$ be a positive integer, and let $a_j,b_j\in\{0,1\}$ for $1\le j\le n$. Write $X_j$ and $Z_j$ for the Pauli $X$ and $Z$ operators acting on qubit $j$ and as the identity on all other qubits. Set $P=\prod_{j=1}^n X_j^{a_j}Z_j^{b_j}$. Write $P=\omega\bigotimes_{j=1}^n\sigma_j$, with all scalar phases collected in $\omega\in\{1,-1,i,-i\}$ and each $\sigma_j\in\{I,X,Y,Z\}$ a standard single-qubit Pauli matrix or the identity $I$. The Pauli weight $\operatorname{wt}(P)$ is the number of indices $j\in\{1,\ldots,n\}$ for which $\sigma_j\ne I$. Then

$$
\operatorname{wt}(P)=\bigl|\{j\in\{1,\ldots,n\}:a_j=1\}\cup\{j\in\{1,\ldots,n\}:b_j=1\}\bigr|.
$$

## Sources

- A. Yu. Kitaev, *Fault-tolerant quantum computation by anyons*, Ann. Physics 303 (2003), 2–30, arXiv:quant-ph/9707021, arXiv §1, p. 4, the displayed binary Pauli product and the definition of its support immediately below.
- E. Dennis, A. Kitaev, A. Landahl and J. Preskill, *Topological quantum memory*, J. Math. Phys. 43 (2002), 4452–4505, arXiv:quant-ph/0110143, arXiv §III.A, p. 5, the definition of Pauli weight in the paragraph introducing code distance.
