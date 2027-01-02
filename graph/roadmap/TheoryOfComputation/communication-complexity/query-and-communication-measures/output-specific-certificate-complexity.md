# Output-specific certificate complexity

Let $n$ be a nonnegative integer, let $f\colon\{0,1\}^n\to\{0,1\}$ be a total Boolean
function, and fix $b\in\{0,1\}$. A certificate for $f$ at $x$ is a set of coordinates $S$
such that $f(y)=f(x)$ whenever $y$ agrees with $x$ on all of $S$. Write $C(f,x)$ for the
least cardinality of such a set. The set of all coordinates is always a certificate, and
an empty certificate is allowed.

The **certificate complexity for output $b$**, denoted $C_b(f)$, is the maximum of $C(f,x)$
over inputs $x$ with $f(x)=b$. It is zero if there are no such inputs.

## Related topics

- [Sensitivity, block sensitivity, and certificates](sensitivity-and-certificates.md)
- [The absent-output case](certificate-complexity-for-eq-zero-of-ab.md)
- [Maximum over the two outputs](certificate-complexity-eq-max.md)

## Sources

- H. Buhrman and R. de Wolf, [Complexity measures and decision tree complexity: a survey](https://homepages.cwi.nl/~rdewolf/publ/qc/dectree.pdf), *Theoretical Computer Science* 288(1), 2002, pp. 21–43, §4.1, Definition 1. The empty-maximum convention is zero.
