# The fragment MS₁ of MS with natural-number parameters

Let the nominal-free [terms](../../term-2.md) of the logic MS of distance spaces be built over the variables $p_1, p_2, \dots$ by complement $\neg$, intersection $\sqcap$ and the [distance tests](../../distance-test.md) $\exists^{= a}$, $\exists^{< a}$, $\exists^{> a}$ and $\exists^{< b}_{> a}$ for nonnegative rational numbers $a$ and $b$, with $a < b$ in the last, and let its [formulas](../../formula-4.md) be built from atoms $s \sqsubseteq t$, for terms $s$ and $t$, by negation $\neg$ and conjunction $\wedge$. For terms $s$ and $t$ and a natural number $b \geq 1$, write

$$
s \sqcup t = \neg(\neg s \sqcap \neg t), \qquad \exists^{\le b}_{> 0} s = \exists^{< b}_{> 0} s \sqcup \exists^{= b} s.
$$

In a [model](../../model-2.md) on a [distance space](../../distance-space.md) $(W, d)$, the [denotation](../../denote.md) of $\exists^{\le b}_{> 0} s$ is the set of points $x \in W$ for which some point $y$ in the denotation of $s$ has $0 < d(x, y) \leq b$, that is, for which the [test](../../holds-3.md) of $\exists^{< b}_{> 0}$ or that of $\exists^{= b}$ holds of $d(x, y)$.

The *$\mathcal{MS}_1[\mathbb{N}]$ terms* are the terms built from the variables by $\neg$, $\sqcap$ and the operators $\exists^{\le b}_{> 0}$ for natural numbers $b \geq 1$. The *$\mathcal{MS}_1[\mathbb{N}]$ formulas* are the formulas built from atoms $s \sqsubseteq t$, for $\mathcal{MS}_1[\mathbb{N}]$ terms $s$ and $t$, by $\neg$ and $\wedge$; they contain no nominal.

## Remarks

The source defines $\mathcal{MS}_1[\mathbb{Q}^+/\mathbb{N}]$ as the part of $\mathcal{MS}[\mathbb{Q}^+/\mathbb{N}]$ in which set terms are formed from set variables with $\sqcap$, $\neg$ and $E^{>0}_{\le b}$, the parameter $b$ ranging over $\mathbb{Q}^+$ or over $\mathbb{N}$, and formulas are built from atoms $s \sqsubseteq t$ with the Boolean connectives (p. 271); the notation $[\mathbb{Q}^+/\mathbb{N}]$ leaves the parameter set $M$ open between $\mathbb{Q}^+$ and $\mathbb{N}$ (p. 266). It lists $E^{> a}_{\le b}$, of which $E^{>0}_{\le b}$ is the case $a = 0$, among abbreviations whose meaning it takes to be evident, and explains them by the example that $E^{\ge a}_{\le b} s$ abbreviates $E^{> a}_{< b} s \sqcup E^{= a} s \sqcup E^{= b} s$ (p. 268); $\sqcup$ is the dual of $\sqcap$, with $s \sqcup t = \neg(\neg s \sqcap \neg t)$ (p. 267). In the full language $\mathcal{MS}[M]$ the four distance operators take their parameters $a$ and $b$ in $M$, with $a < b$ for the interval operator (p. 267), and the interval operator $E^{> a}_{< b}$ sends $s$ to the set of points $x \in W$ that have a point $y$ of $s^{\mathfrak{B}}$ with $a < d(x, y) < b$ (p. 268). An atom $s \sqsubseteq t$ abbreviates the equation $s \sqcap t \doteq s$ (p. 267). The page writes $\exists$ for the source's $E$, reads $E^{>0}_{\le b} s$ as $E^{>0}_{< b} s \sqcup E^{= b} s$, as the source's example does for $E^{\ge a}_{\le b}$, and takes $b \geq 1$, since $E^{>0}_{< b}$ needs $0 < b$.

## Depends on

- [Term](../../term-2.md)
- [Formula](../../formula-4.md)
- [Distance Test](../../distance-test.md)
- [Model](../../model-2.md)
- [Distance Space](../../distance-space.md)
- [Denote](../../denote.md)
- [Holds](../../holds-3.md)

## Sources

- O. Kutz, F. Wolter, H. Sturm, N.-Y. Suzuki and M. Zakharyaschev, "Logics of Metric Spaces", *ACM Transactions on Computational Logic* 4(2):260–294, 2003, doi:10.1145/635499.635504; read in the publisher's PDF as archived by the Internet Archive on 2 June 2020, <https://web.archive.org/web/20200602002840/https://dl.acm.org/doi/pdf/10.1145/635499.635504?download=true>, whose page numbers are used: Section 2.1, p. 266 (the notation $[\mathbb{Q}^+/\mathbb{N}]$), Section 2.2, pp. 267–268 (the language $\mathcal{MS}[M]$, its semantics and abbreviations), and Section 3, p. 271 (the fragment $\mathcal{MS}_1$).
