# Time evolution of a quantum Turing machine

Take a finite tape alphabet $\Sigma$ with a blank, a finite state set $Q$ with distinct initial and final states, and moves $D=\{-1,0,1\}$ (left, stay, right). A generalized quantum Turing machine has a table of complex amplitudes $\delta(p,\sigma;\tau,q,d)$ for $p,q\in Q$, $\sigma,\tau\in\Sigma$, $d\in D$. Real and imaginary parts must be computable to error $2^{-r}$ in time polynomial in the positive integer $r$.

Use an orthonormal basis indexed by configurations $(p,x,j)$, where the tape $x:\mathbb Z\to\Sigma$ is blank outside a finite set and the head is at $j\in\mathbb Z$. One step is the linear map on finite superpositions given by

$$
U|p,x,j\rangle=\sum_{\tau,q,d}\delta(p,x(j);\tau,q,d)\,|q,x[j\gets\tau],j+d\rangle,
$$

where the update changes just cell $j$. Initially the head is at $0$ in the initial state. A final configuration has the final internal state.

## Depends on

- [Hilbert space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)

## Sources

- T. S. Cubitt, D. Perez-Garcia and M. M. Wolf, [*Undecidability of the spectral gap*](https://arxiv.org/pdf/1502.04573v5), Forum of Mathematics, Pi 10 (2022), e14; read in arXiv:1502.04573v5, whose numbering and pages are used: §3, Definitions 11–13, pp. 26–27.
