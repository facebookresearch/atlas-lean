# The complete reversible machine encoding gives an element of 2V

Let $M$ be a complete reversible Turing machine with state set $S$, tape alphabet $A$ of size at least two, and successor map $F$. Write $C=\{0,1\}^{\mathbb Z_{>0}}$, and use the discrete topology on the finite sets and the product topology on the sequence and configuration spaces. Choose finite binary words $\sigma_s$ for $s\in S$ and nonempty finite binary words $\alpha_a$ for $a\in A$. Require each family separately to partition $C$ into its prefix cylinders, where the cylinder for a word $u$ is $\{u\omega:\omega\in C\}$. Let $e:A^{\mathbb Z_{>0}}\to C$ be the concatenation encoding for the words $\alpha_a$. Under the configuration homeomorphism

$$
\Phi(s,\tau)=\bigl(\sigma_s e(\tau(-1),\tau(-2),\ldots),\ e(\tau(0),\tau(1),\ldots)\bigr)
$$

from $S\times A^{\mathbb Z}$ to $C^2$, the conjugate $\Phi\circ F\circ\Phi^{-1}$ belongs to the Brin–Thompson group $2V$.

## Depends on

- [Complete reversible Turing machine](complete-reversible-turing-machine.md)
- [A binary prefix partition gives a bijective sequence encoding](binary-prefix-sequence-encoding.md)
- [Brin–Thompson group nV](brin-thompson-group.md)

## Proof depends on

- [The successor map of a complete reversible machine is bijective](complete-reversible-transition-bijection.md)

## Sources

- J. Belk and C. Bleak, "Some undecidability results for asynchronous transducers and the Brin–Thompson group 2V", Transactions of the American Mathematical Society 369 (2017), 3157–3172, doi:10.1090/tran/6963; arXiv:1405.0982v1, Section 1, p. 2, and Section 4, configuration encoding and Theorem 4.2, pp. 6–8.
