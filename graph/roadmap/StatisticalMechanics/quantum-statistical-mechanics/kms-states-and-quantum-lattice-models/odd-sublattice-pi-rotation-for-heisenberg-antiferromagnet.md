# Odd-sublattice $\pi$-rotation of the Heisenberg antiferromagnet

Rotating every spin on one sublattice by $\pi$ about the second spin axis turns the first and third antiferromagnetic spin couplings into ferromagnetic couplings while leaving the second coupling antiferromagnetic.

Let $\mathbb{T}_L^d$ be a periodic hypercubic torus of even side $L$, let $e_1,\ldots,e_d$ be its coordinate directions, and write $\varepsilon_x=(-1)^{x_1+\cdots+x_d}$. With unit coupling, use the Dyson–Lieb–Simon finite-volume convention

$$
H_L
=
\sum_{x\in\mathbb{T}_L^d}\sum_{j=1}^d
\left(S_x^1S_{x+e_j}^1+S_x^2S_{x+e_j}^2+S_x^3S_{x+e_j}^3\right).
$$

(The oriented sum retains both occurrences of a periodic bond when $L=2$.) Define the local unitary

$$
U = \prod_{x:\,\varepsilon_x=-1} e^{i\pi S_x^2}.
$$

**Lemma (Dyson–Lieb–Simon, 1978).** Conjugation by $U$ sends

$$
S_x^1 \longmapsto \varepsilon_x S_x^1,
\qquad
S_x^2 \longmapsto S_x^2,
\qquad
S_x^3 \longmapsto \varepsilon_x S_x^3,
$$

and therefore

$$
U H_L U^*
=
\sum_{x\in\mathbb{T}_L^d}\sum_{j=1}^d
\left(-S_x^1S_{x+e_j}^1+S_x^2S_{x+e_j}^2-S_x^3S_{x+e_j}^3\right).
$$

In the standard $S^3$ eigenbasis, $S^1$ and $S^3$ have real matrix entries and $S^2$ has purely imaginary matrix entries. Hence the rotated Hamiltonian has ferromagnetically coupled real components $1$ and $3$ and an antiferromagnetically coupled imaginary component $2$.

## Depends on

- [Quantum Heisenberg and Fermi–Hubbard lattice Hamiltonians](quantum-spin-and-hubbard-lattice-hamiltonians.md): nearest-neighbor spin-$S$ Heisenberg antiferromagnet

## Proof depends on

- [Quantum Heisenberg and Fermi–Hubbard lattice Hamiltonians](quantum-spin-and-hubbard-lattice-hamiltonians.md): spin commutation relations and the action of spin rotations

## Sources

- F. J. Dyson, E. H. Lieb, and B. Simon, "Phase transitions in quantum spin systems with isotropic and nonisotropic interactions", *Journal of Statistical Physics* 18 (1978), 335–383, proof of Theorem 6.1, p. 366, [doi:10.1007/BF01106729](https://doi.org/10.1007/BF01106729).
