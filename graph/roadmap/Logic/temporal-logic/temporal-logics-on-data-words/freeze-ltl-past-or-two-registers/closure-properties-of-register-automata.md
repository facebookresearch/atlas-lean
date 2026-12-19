# Boolean closure properties of register automata

**Theorem (Demri and Lazić, Theorem 2.7).** Fix a finite alphabet $\Sigma$ and consider [weak register automata](two-way-alternating-register-automata.md) over $\Sigma$, taking complements relative to the collection of finite (resp., infinite) [data words](data-words.md) over $\Sigma$; each closure construction below realizes the stated Boolean operation simultaneously on finite and on infinite data words:

1. *Complementation.* For every $d \in \{1, 2\}$ and $n \in \mathbb N$, complementation preserves both $d\mathrm{ARA}_n$ and $d\mathrm{DRA}_n$, while interchanging $d\mathrm{NRA}_n$ with $d\mathrm{URA}_n$: any $\mathcal A \in d\mathrm{NRA}_n$ has a complementary automaton $\overline{\mathcal A} \in d\mathrm{URA}_n$, and vice versa.
2. *One-way union and intersection.* Every one-way class $1\mathrm{CRA}$ ($C \in \{\mathrm A, \mathrm N, \mathrm U, \mathrm D\}$) admits both union and intersection. Starting from $\mathcal A_1 \in 1\mathrm{CRA}_{n_1}$ and $\mathcal A_2 \in 1\mathrm{CRA}_{n_2}$ over $\Sigma$, $\max(n_1, n_2)$ registers suffice for union when $C \in \{\mathrm N, \mathrm A\}$ and for intersection when $C \in \{\mathrm U, \mathrm A\}$, whereas $n_1 + n_2$ registers suffice for union when $C \in \{\mathrm U, \mathrm D\}$ and for intersection when $C \in \{\mathrm N, \mathrm D\}$.
3. *Two-way union and intersection.* Intersection preserves $2\mathrm{URA}$, union preserves $2\mathrm{NRA}$, and both operations preserve $2\mathrm{ARA}$; from inputs over $\Sigma$ having $n_1$ and $n_2$ registers, each resulting automaton uses at most $\max(n_1, n_2)$ registers.

Moreover, under the standard bitstring coding of register automata, each witness automaton above can be constructed by a [log-space computable](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-computable.md) procedure from the given automaton (for complement) or pair of automata (for union and intersection).

## Depends on

- [Data words](data-words.md)
- [Two-way weak alternating register automata over data words](two-way-alternating-register-automata.md)
- [Log-space computable functions](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-computable.md)

## Proof depends on

- [Positional determinacy and consistent signature characterization of weak games](weak-games-consistent-signature-characterization.md)

## Sources

- Stéphane Demri and Ranko Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), article 16, pp. 1–30, 2009, doi:10.1145/1507244.1507246 (not read; unverified); arXiv:cs/0610027v3 (<https://arxiv.org/abs/cs/0610027v3>, dated 3 April 2008, 29 pp., accepted April 2008): Section 2.5, Theorem 2.7 and its proof with Figure 5 (pp. 9–11).
- M. Kaminski and N. Francez, "Finite-memory automata", *Theoretical Computer Science* 134(2):329–363, 1994, Theorem 3 (not read; unverified), cited by Demri and Lazić (p. 10) for the product construction for $1\mathrm{NRA}$ intersection.
