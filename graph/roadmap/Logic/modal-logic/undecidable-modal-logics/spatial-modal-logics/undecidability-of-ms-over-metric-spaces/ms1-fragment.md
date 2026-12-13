# The fragment MS₁ of MS with natural-number parameters

Let the nominal-free [terms](../../term-2.md) of the logic MS of distance spaces be built over the variables $p_1, p_2, \dots$ by complement $\neg$, intersection $\sqcap$ and the [distance tests](../../distance-test.md) $\exists^{= a}$, $\exists^{< a}$, $\exists^{> a}$ and $\exists^{< b}_{> a}$ for nonnegative rational numbers $a$ and $b$, with $a < b$ in the last, and let its [formulas](../../formula-4.md) be built from atoms $s \sqsubseteq t$, for terms $s$ and $t$, by negation $\neg$ and conjunction $\wedge$. For terms $s$ and $t$ and a natural number $b \geq 1$, write

$$
s \sqcup t = \neg(\neg s \sqcap \neg t), \qquad \exists^{\le b}_{> 0} s = \exists^{< b}_{> 0} s \sqcup \exists^{= b} s.
$$

In a [model](../../model-2.md) on a [distance space](../../distance-space.md) $(W, d)$, the [denotation](../../denote.md) of $\exists^{\le b}_{> 0} s$ is the set of points $x \in W$ for which some point $y$ in the denotation of $s$ has $0 < d(x, y) \leq b$, that is, for which the [test](../../holds-3.md) of $\exists^{< b}_{> 0}$ or that of $\exists^{= b}$ holds of $d(x, y)$.

The *$\mathcal{MS}_1[\mathbb{N}]$ terms* are the terms built from the variables by $\neg$, $\sqcap$ and the operators $\exists^{\le b}_{> 0}$ for natural numbers $b \geq 1$. The *$\mathcal{MS}_1[\mathbb{N}]$ formulas* are the formulas built from atoms $s \sqsubseteq t$, for $\mathcal{MS}_1[\mathbb{N}]$ terms $s$ and $t$, by $\neg$ and $\wedge$; they contain no nominal.

## Remarks

The source defines: "$\mathcal{MS}_1[\mathbb{Q}^+/\mathbb{N}]$ is the fragment of $\mathcal{MS}[\mathbb{Q}^+/\mathbb{N}]$ whose set terms are constructed from set variables, the operators $\sqcap$, $\neg$, and $E^{>0}_{\le b}$ for $b \in \mathbb{Q}^+/\mathbb{N}$, and whose formulas are Boolean combinations of atoms of the form $s \sqsubseteq t$." (p. 271), after "Recall that the notation $\mathcal{FM}[\mathbb{Q}^+/\mathbb{N}]$ means that $M$ can be either of $\mathbb{Q}^+$ and $\mathbb{N}$." (p. 266). It introduces the operator as an abbreviation: "In what follows, we will be using abbreviations like $E^{\le a} s$, $E^{\ge a}$, $E^{\ge a}_{\le b} s$, $E^{\ge a}_{< b}$ and $E^{> a}_{\le b}$, the meaning of which should be clear. For instance, $E^{\ge a}_{\le b} s$ stands for $E^{> a}_{< b} s \sqcup E^{= a} s \sqcup E^{= b} s$." (p. 268), where "$\sqcup$ is the dual of $\sqcap$ (i.e., $s \sqcup t = \neg(\neg s \sqcap \neg t)$)" (p. 267), the set term constructors $E^{< a}$, $E^{> a}$, $E^{= a}$ and $E^{> a}_{< b}$ are taken "where $a, b \in M$ and $a < b$" (p. 267), and "$(E^{> a}_{< b} s)^{\mathfrak{B}} = \{x \in W : \exists y \in W\, (a < d(x, y) < b \;\&\; y \in s^{\mathfrak{B}})\}$" (p. 268). Its inclusion atoms abbreviate equations: "Here, $s \sqsubseteq t$ stands for $s \sqcap t \doteq s$." (p. 267). The page writes $\exists$ for the source's $E$, reads $E^{>0}_{\le b} s$ as $E^{>0}_{< b} s \sqcup E^{= b} s$, as the source's example does for $E^{\ge a}_{\le b}$, and takes $b \geq 1$, since $E^{>0}_{< b}$ needs $0 < b$.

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
