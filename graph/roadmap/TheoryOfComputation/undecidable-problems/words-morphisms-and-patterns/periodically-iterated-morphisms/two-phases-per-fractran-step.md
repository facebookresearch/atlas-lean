# One Fractran step in two PD0L phases

Use the erasing PD0L encoding of a Fractran program $F$ with common denominator $d$. Write $H_t$ for one substitution starting with $h_{t\bmod d}$ at the first letter and advancing through the cycle. Set $X=\iota^{d-1}$ for the encoding's padding letter $\iota$. For an integer $N\ge 1$, write $N=qd+r$ with $0\le r<d$.

The phase-zero substitution on the block for $N$ produces the word

$$
H_0(a^N bX)=(AX)^q B\iota^{d-1-r},
$$

of length $d(q+1)-r$. If the Fractran step $F(N)$ is defined, the next substitution, starting at phase $r$, gives

$$
H_r\big((AX)^q B\iota^{d-1-r}\big)=a^{F(N)}bX,
$$

of length $F(N)+d$. The first substitution records the quotient in the number of letters $A$; the second uses the remainder to select the applicable fraction.

## Depends on

- [The erasing PD0L encoding of a Fractran program](erasing-fractran-encoding.md)

## Proof depends on

- [Concatenation under a cyclic substitution](cyclic-substitution-on-concatenation.md)
- [Fraction selection by a residue](fraction-selection-by-residue.md)

## Sources

- J. Endrullis and D. Hendriks, [“On periodically iterated morphisms”](https://doi.org/10.1145/2603088.2603152), CSL-LICS 2014; [arXiv:1207.2336v1](https://arxiv.org/abs/1207.2336v1), Lemma 1.2 (starting phase), Definition 3.1 and Lemma 3.4, equations (9)–(10) and proof.
