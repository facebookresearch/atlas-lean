# Solomonoff's prior can fail to learn that every second symbol repeats its predecessor

**Theorem (Lattimore–Hutter–Gavane, binary reference construction).** On the binary alphabet, use the authors’ reference universal monotone machine $U_M$ described below. For [Solomonoff's prior](solomonoff-s-prior-and-the-measure-mixture.md) $M$ there is an infinite string $z_{1:\infty}$ with $z_{2t} = z_{2t-1}$ for all $t > 0$ such that

$$\liminf_{t \to \infty} M(z_{1:2t} \mid z_{<2t}) < 1,$$

where $M(z_{1:2t} \mid z_{<2t}) = M(z_{1:2t}) / M(z_{<2t})$.

## Remarks

The source's claims beyond the statement above. Lattimore, Hutter and Gavane (Section 4) present the theorem as the negative counterpart of their result for the normalised prior: the normalised conditional probabilities converge to $1$ on recursive sub-patterns, while raw prediction by $M$ can fail on repeated bits.

## Expansion

Lattimore, Hutter and Gavane state and prove the theorem over the binary alphabet, for their reference universal monotone machine $U_M$, which runs the $i$-th machine of an enumeration of monotone machines on input $i'p$ for a prefix code $i'$ of $i$. They say that their results do not depend on the choice of the universal machine (footnote 3, Section 2). Their proof is for the binary alphabet, and they expect, without proving it, that it carries over to any finite alphabet (Section 5). Leike and Hutter apply the theorem over a general finite alphabet and an arbitrary reference machine. To justify this broader use, extend the repeated-symbol argument to every finite alphabet with at least two symbols and justify the choice of reference machine. In particular, check Lemmas 13 and 14 in the proposed setting rather than assuming that the binary proof applies unchanged.

## Depends on

- [Solomonoff's prior and the measure mixture](solomonoff-s-prior-and-the-measure-mixture.md)

## Sources

- T. Lattimore, M. Hutter and V. Gavane, "Universal prediction of selected bits", in *Algorithmic Learning Theory (ALT 2011)*, Lecture Notes in Computer Science 6925, pp. 262–276, Springer, 2011; read in the version arXiv:1107.5531v1, <https://arxiv.org/abs/1107.5531v1>: Theorem 12 (Section 4), with the function $f(z) = z_{\ell(z)}$ for $\ell(z)$ odd and $f(z) = \epsilon$ otherwise, so that $\omega_{2n} = f(\omega_{<2n}) \equiv \omega_{2n-1}$; Definitions 4 and 5 and Theorem 6 (Section 2) for the reference machine $U_M$.
- J. Leike and M. Hutter, "On the computability of Solomonoff induction and knowledge-seeking", in *Algorithmic Learning Theory (ALT 2015)*, Lecture Notes in Computer Science 9355, pp. 364–378, Springer, 2015, doi:10.1007/978-3-319-24486-0_24; numbering of the version arXiv:1507.04124v1: the proof of Theorem 6, which applies the theorem in its own setting.
