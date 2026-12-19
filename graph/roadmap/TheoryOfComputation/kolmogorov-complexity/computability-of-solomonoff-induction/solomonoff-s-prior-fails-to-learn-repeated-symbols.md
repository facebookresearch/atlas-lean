# Solomonoff's prior can fail to learn that every second symbol repeats its predecessor

**Theorem (Lattimore–Hutter–Gavane).** For [Solomonoff's prior](solomonoff-s-prior-and-the-measure-mixture.md) $M$ there is an infinite string $z_{1:\infty}$ with $z_{2t} = z_{2t-1}$ for all $t > 0$ such that

$$\liminf_{t \to \infty} M(z_{1:2t} \mid z_{<2t}) < 1,$$

where $M(z_{1:2t} \mid z_{<2t}) = M(z_{1:2t}) / M(z_{<2t})$.

## Remarks

The source's claims beyond the statement above. Lattimore, Hutter and Gavane write: "The following theorem is the corresponding negative result that while the conditional distribution of $M_{norm}$ converges to $1$ on recursive sub-patterns, $M$ can fail to do so." (Section 4).

## Expansion

Lattimore, Hutter and Gavane state and prove the theorem over the binary alphabet, for their reference universal monotone machine $U_M$, which runs the $i$-th machine of an enumeration of monotone machines on input $i'p$ for a prefix code $i'$ of $i$. On the reference machine they write: "All the results in this paper are independent of universal Turing machine." (footnote 3, Section 2). On the alphabet they write: "Note that we have only proven the binary case, but expect the proof will go through identically for arbitrary finite alphabet." (Section 5). Leike and Hutter apply the theorem over a general finite alphabet and an arbitrary reference machine. The remaining gap is therefore the alphabet. A good expansion states Lemmas 13 and 14 of Lattimore, Hutter and Gavane as pages, for the setting a source covers. It either finds a source for alphabets with more than two symbols, or restricts this statement and its dependents to the binary alphabet.

## Depends on

- [Solomonoff's prior and the measure mixture](solomonoff-s-prior-and-the-measure-mixture.md)

## Sources

- T. Lattimore, M. Hutter and V. Gavane, "Universal prediction of selected bits", in *Algorithmic Learning Theory (ALT 2011)*, Lecture Notes in Computer Science 6925, pp. 262–276, Springer, 2011; read in the version arXiv:1107.5531v1, <https://arxiv.org/abs/1107.5531v1>: Theorem 12 (Section 4), with the function $f(z) = z_{\ell(z)}$ for $\ell(z)$ odd and $f(z) = \epsilon$ otherwise, so that $\omega_{2n} = f(\omega_{<2n}) \equiv \omega_{2n-1}$; Definitions 4 and 5 and Theorem 6 (Section 2) for the reference machine $U_M$.
- J. Leike and M. Hutter, "On the computability of Solomonoff induction and knowledge-seeking", in *Algorithmic Learning Theory (ALT 2015)*, Lecture Notes in Computer Science 9355, pp. 364–378, Springer, 2015, doi:10.1007/978-3-319-24486-0_24; numbering of the version arXiv:1507.04124v1: the proof of Theorem 6 ("According to [8, Thm. 12] there is an infinite string $z_{1:\infty}$ such that $z_{2t} = z_{2t-1}$ for all $t > 0$ and $\liminf_{t\to\infty} M(z_{1:2t} \mid z_{<2t}) < 1$."), which applies it in its own setting.
