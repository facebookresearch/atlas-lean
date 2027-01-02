# Partial derivatives are normalized Brzozowski derivatives

Let $r$ and $s$ be regular expressions over an alphabet with decidable equality, and let $a$ and $b$ be letters of that alphabet. Write $0$ for the empty-language expression, $1$ for the empty-word expression, and $r+s$, $r\cdot s$ and $r^*$ for sum, concatenation and star. For a finite set $R$ of regular expressions, put $R\odot s=\{t\cdot s:t\in R\}$.

Define $\mathrm{pset}$ from regular expressions to finite sets of regular expressions by $\mathrm{pset}\,0 = \emptyset$, $\mathrm{pset}\,1 = \{1\}$, $\mathrm{pset}\,b = \{b\}$,
$\mathrm{pset}(r + s) = \mathrm{pset}\,r \cup \mathrm{pset}\,s$, $\mathrm{pset}(r \cdot s) = \mathrm{pset}\,r \odot s$ and $\mathrm{pset}(r^*) = \{r^*\}$. Then

$$\mathrm{pset}(\partial_a r) = \mathrm{pder}_a r.$$

Here $\partial_a r$ is the [Brzozowski derivative](brzozowski-derivatives.md) and $\mathrm{pder}_a r$ is the set of [Antimirov partial derivatives](antimirov-partial-derivatives.md), both by the letter $a$.

## Remarks

The source's claims beyond the statement above. In Section 4.2 (p. 9 of the authors' copy), Nipkow and Traytel represent a finite set of expressions by a sum in a fixed order. Using such sums, a normalization on expressions simulates partial derivatives. It removes zero terms and distributes concatenation over sums in the left factor. Equality of the resulting normal forms and [ACI equivalence](aciequiv.md) are incomparable: neither equivalence relation includes the other.

## Sources

- T. Nipkow and D. Traytel, "Unified decision procedures for regular expression equivalence", *Interactive Theorem Proving (ITP 2014)*, Lecture Notes in Computer Science 8558, Springer, 2014, author copy <https://www21.in.tum.de/~nipkow/pubs/regex_equiv.pdf>: Section 4.2, the function $\mathrm{pset}$, the identity $\mathrm{pset}\,(\mathrm{der}\,a\,r) = \mathrm{pder}\,a\,r$ ("a direct connection between pder and der that seems not to have been covered in the literature") and the normalization that follows it.
