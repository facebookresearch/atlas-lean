# A weak parity predictor inside a threshold polynomial

On the uniform $n$-bit cube let a real polynomial $p$ have Fourier degree at most $d$ and
positive mean square. Let $f$ take signs and agree with the sign of $p$ wherever $p$ is
nonzero; either sign is allowed at a tie. Write $A$ for the nonzero Fourier support of $p$.
The sum of squared coefficients of $f$ over $A$, multiplied by $9^d$, is at least one.
In particular some parity in $A$ has squared correlation with $f$ at least
$1/(9^d|A|)$, so choosing its sign yields a weak predictor.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Theorem 5.9, p. 116, gives a degree-only Fourier weight bound for a threshold function; the Bonami lemma, p. 250, gives a fourth-moment estimate. The support-sensitive predictor bound with arbitrary choices at zeros of the separator is proved here.
