# Order-invariant fixed-point logic

Let $\mathrm{FP}$ be [least fixed-point logic](finite-model-theory/logics-on-finite-structures-as-query-languages.md). For a structure $\mathfrak B$ write $|\mathfrak B|$ for the number of elements of its universe. For a vocabulary $\tau$ let $\le_\tau\notin\tau$ be a binary relation symbol. A sentence $\varphi$ of vocabulary $\tau\cup\{\le_\tau\}$ is *order invariant on* a $\tau$-structure $\mathfrak A$ if for any two linear orders $\le_1,\le_2$ on $\mathfrak A$, $(\mathfrak A,\le_1)\models\varphi$ iff $(\mathfrak A,\le_2)\models\varphi$.

The logic $\mathrm{OFP}$ has $\mathrm{OFP}[\tau]=\mathrm{FP}[\tau\cup\{\le_\tau\}]$ for every $\tau$. For a $\tau$-structure $\mathfrak A$ and $\varphi\in\mathrm{OFP}[\tau]$, $\mathfrak A\models_{\mathrm{OFP}}\varphi$ iff both of the following hold:

1. $\varphi$ is order invariant on every $\tau$-structure $\mathfrak B$ with $|\mathfrak B|\le|\mathfrak A|$;
2. $(\mathfrak A,\le)\models_{\mathrm{FP}}\varphi$ for some linear order $\le$ of $\mathfrak A$, and hence for all linear orders $\le$ of $\mathfrak A$.

## Depends on

- [Logics on finite structures as query languages](finite-model-theory/logics-on-finite-structures-as-query-languages.md)
- [Logics and capturing polynomial time](logics-and-capturing-polynomial-time.md)

## Proof depends on

None.

## Sources

- M. Grohe, "The Quest for a Logic Capturing PTIME", *LICS 2008*, pp. 267–271, author copy <https://www.ai.rwth-aachen.de/global/show_document.asp?id=aaaaaaaaabbtbxq>: the example after the condition (C2'') in the section "Logics capturing PTIME", credited there to Gurevich [28] and to Nash, Remmel and Vianu [43].
