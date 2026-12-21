# MSO with the ultimately periodic quantifier is undecidable on ω-words

Satisfiability over $\omega$-words of monadic second-order logic extended by a quantifier over ultimately periodic sets is undecidable, answering a question of Bojańczyk and Colcombet.

**Theorem (Bojańczyk, Daviaud, Guillon, Penelle and Sreejith).** Satisfiability over $\omega$-words is undecidable for [MSO+P](mso-with-the-ultimately-periodic-quantifier.md): no algorithm decides, given an MSO+P sentence over a finite alphabet, whether some $\omega$-word satisfies it (Theorem 1.4 of the source).

Since the letter predicates of an $\omega$-word can be quantified existentially as sets, the MSO+P theory of $(\mathbb{N}, <)$ is undecidable as well, in contrast with plain MSO, which is decidable by Büchi's theorem.

## Depends on

- [Monadic second-order logic with the ultimately periodic quantifier](mso-with-the-ultimately-periodic-quantifier.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [The MSO+U theory of the natural numbers with order is undecidable](the-mso-u-theory-of-the-natural-numbers-with.md)
- [The unbounding quantifier and the binary counting predicate are effectively equivalent](mso-u-and-u2-effective-equivalence.md)
- [Unbounded consecutive gaps are definable in MSO+P](unbounded-gaps-definable-in-mso-p.md)

## Expansion

The remaining part of the effective equivalence in Theorem 1.3 is Lemma 2.3, which translates between MSO with $\mathsf U_2$ and MSO with $\mathsf U_1$. In one direction, express $\mathsf U_1(X)$ as $\mathsf U_2(X,\mathbb N\setminus X)$. In the other, reduce the counting condition in $\mathsf U_2(R,I)$ to unbounded dimension of the encoded vector sequence and apply Lemma 2.4, whose proof is in Section 3. Combining Lemmas 2.2 and 2.3 gives the effective equivalence. The translation from MSO+U to MSO with $\mathsf U_1$ transfers undecidability from the MSO+U theory of the natural-number order, viewed as satisfiability over a one-letter alphabet. For the next reduction, replace each $\mathsf U_1$ atom by the linked MSO+P formula, using fresh bound variables. That formula tests infinitude of the input in ordinary MSO and requires every infinite ultimately periodic set to contain two positions with no input position strictly between them. The substitution is effective and preserves truth on every $\omega$-word, so a satisfiability algorithm for MSO+P would decide satisfiability for MSO with $\mathsf U_1$.

## Sources

- M. Bojańczyk, L. Daviaud, B. Guillon, V. Penelle and A. V. Sreejith, "Undecidability of a weak version of MSO+U", *Logical Methods in Computer Science* 16(1), 2020, paper 12, doi:10.23638/LMCS-16(1:12)2020; read as arXiv:1807.08506v5, <https://arxiv.org/abs/1807.08506v5>: Theorem 1.4 (MSO+P) and Theorem 1.3 (MSO+U and MSO+U$_1$ define the same languages) in Section 1, with the proof of Theorem 1.3 in Sections 2 and 3 and the reduction from MSO+U$_1$ to MSO+P in the proof of Theorem 1.4 in Section 4 ("How MSO+U may talk about ultimate periodicity").
