# Boolean closure properties of register automata

**Theorem (Demri and Lazić, Theorem 2.7).** For the classes of [weak register automata](two-way-alternating-register-automata.md) over a given finite alphabet $\Sigma$, where complement is taken within the set of all finite (resp., infinite) [data words](data-words.md) over $\Sigma$ and every construction simultaneously satisfies the stated language identity over both finite and infinite data words:

1. For each $d \in \{1, 2\}$ and $n \in \mathbb N$, the classes $d\mathrm{ARA}_n$ and $d\mathrm{DRA}_n$ are closed under complement, and $d\mathrm{NRA}_n$ is dual to $d\mathrm{URA}_n$: for every $\mathcal A \in d\mathrm{NRA}_n$ there is $\overline{\mathcal A} \in d\mathrm{URA}_n$ recognizing its complement, and conversely.
2. For each $C \in \{\mathrm A, \mathrm N, \mathrm U, \mathrm D\}$, the class $1\mathrm{CRA}$ is closed under intersection and union. Given $\mathcal A_1 \in 1\mathrm{CRA}_{n_1}$ and $\mathcal A_2 \in 1\mathrm{CRA}_{n_2}$ over $\Sigma$, for intersections when $C \in \{\mathrm U, \mathrm A\}$ and for unions when $C \in \{\mathrm N, \mathrm A\}$, an automaton with $\max(n_1, n_2)$ registers suffices; in the remaining cases (intersections for $C \in \{\mathrm N, \mathrm D\}$ and unions for $C \in \{\mathrm U, \mathrm D\}$), $n_1 + n_2$ registers suffice.
3. The class $2\mathrm{URA}$ is closed under intersection, $2\mathrm{NRA}$ is closed under union, and $2\mathrm{ARA}$ is closed under both intersection and union; given automata over $\Sigma$ with $n_1$ and $n_2$ registers, $\max(n_1, n_2)$ registers suffice in each case.

In every case above, a required automaton is [computable in logarithmic space](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-computable.md) from the input automaton or pair of automata (under the standard bitstring coding of register automata).

## Depends on

- [Data words](data-words.md)
- [Two-way weak alternating register automata over data words](two-way-alternating-register-automata.md)
- [Log-space computable functions](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-computable.md)

## Proof depends on

- [Positional determinacy and consistent signature characterization of weak games](weak-games-consistent-signature-characterization.md)

## Sources

- Stéphane Demri and Ranko Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), article 16, pp. 1–30, 2009, doi:10.1145/1507244.1507246 (not read; unverified); arXiv:cs/0610027v3 (<https://arxiv.org/abs/cs/0610027v3>, dated 3 April 2008, 29 pp., accepted April 2008): Section 2.5, Theorem 2.7 and its proof with Figure 5 (pp. 9–11).
- M. Kaminski and N. Francez, "Finite-memory automata", *Theoretical Computer Science* 134(2):329–363, 1994, Theorem 3 (not read; unverified), cited by Demri and Lazić (p. 10) for the product construction for $1\mathrm{NRA}$ intersection.
