# Rogers-universality implies domain universality and existence of an honest effective universal function

Every Rogers-universal unary numerical partial function is unary universal for the set of unary partial recursive functions in the sense of Dershowitz and Falkovich, and when effective it yields an honest effective universal function via an effective bijective pairing.

Let $\{\varphi_z\}_{z \in \mathbb{N}}$ be a standard enumeration (possibly with repetitions of extensional functions) of the set $\Phi$ of unary partial recursive functions on $\mathbb{N}$. Let $\psi : \mathbb{N} \rightharpoonup \mathbb{N}$ be a Rogers-universal unary numerical partial function, so that $\varphi_z(x) = \gamma(\psi(\langle z, x \rangle))$ (Kleene equality) for all $z, x \in \mathbb{N}$ for some effective bijection $\gamma : \mathbb{N} \to \mathbb{N}$ and effective injective pairing $\langle \cdot, \cdot \rangle : \mathbb{N} \times \mathbb{N} \hookrightarrow \mathbb{N}$.

**Theorem (Dershowitz–Falkovich).** Choose one representative index $\#\varphi \in \mathbb{N}$ for each distinct extensional function $\varphi \in \Phi$ such that $\varphi_{\#\varphi} = \varphi$ (for example, the least such index).

1. The function $\psi$ is unary universal for $\Phi$ via the pairing $\langle \cdot, \cdot \rangle$ (under the two-representation definition), with encoding $\# : \Phi \to \mathbb{N}$, input representation $\rho = \operatorname{id}_{\mathbb{N}}$, and output representation $\sigma = \gamma^{-1}$, meaning $\psi(\langle \#\varphi, x \rangle) = \gamma^{-1}(\varphi(x))$ (Kleene equality) for every $\varphi \in \Phi$ and $x \in \mathbb{N}$.
2. Given any effective bijective pairing $\langle\!\langle \cdot, \cdot \rangle\!\rangle : \mathbb{N} \times \mathbb{N} \to \mathbb{N}$ with effective projections $\pi_1, \pi_2 : \mathbb{N} \to \mathbb{N}$, the function $\psi'(r) := \psi(\langle \pi_1(r), \pi_2(r) \rangle)$ satisfies $\psi'(\langle\!\langle \#\varphi, x \rangle\!\rangle) = \gamma^{-1}(\varphi(x))$ (Kleene equality) for every $\varphi \in \Phi$ and $x \in \mathbb{N}$, so $\psi'$ is an honest universal function for $\Phi$ via $\langle\!\langle \cdot, \cdot \rangle\!\rangle$ (under $\rho = \operatorname{id}_{\mathbb{N}}$ and $\sigma = \gamma^{-1}$); in particular, whenever $\psi$ is effective (as in Rogers's recursive-function setting), $\psi'$ is an honest effective universal function for $\Phi$.

## Depends on

- [Simulation across domains and honest universality](domain-simulation-and-honest-universality.md)

## Proof depends on

- [Simulation across domains and honest universality](domain-simulation-and-honest-universality.md)

## Sources

- N. Dershowitz and E. Falkovich, "Honest universality", *Philosophical Transactions of the Royal Society A* 370(1971):3340–3348, 2012, [doi:10.1098/rsta.2012.0220](https://doi.org/10.1098/rsta.2012.0220); read in the authors' PDF copy ([PDF](https://www.cs.tau.ac.il/~nachumd/papers/HonestUniversality.pdf), pages 1–11): Section 6, Theorem 8 (p. 8).
- U. Boker and N. Dershowitz, "Honest Computability and Complexity", in *Martin Davis on Computability, Computational Logic, and Mathematical Foundations*, Outstanding Contributions to Logic 10, Springer, 2016, pp. 151–173, [doi:10.1007/978-3-319-41842-1_6](https://doi.org/10.1007/978-3-319-41842-1_6); read in the authors' PDF copy ([PDF](https://faculty.runi.ac.il/udiboker/files/Honest.pdf), pages 1–22): Section 6.7, Theorem 16 (p. 16).
